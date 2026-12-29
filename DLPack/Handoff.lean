import DLPack.Exchange

/-! A versioned CPU handoff over one known allocation. The requested transform
and the descriptor seen inside the capsule are separate observations. -/
namespace DLPack

inductive CapsuleName
  | fresh | used
  deriving Repr, DecidableEq

structure Header where
  before : CapsuleName
  after : CapsuleName
  version : List Nat
  device : List Nat
  flags : Nat
  deriving Repr

/-- Deliberately narrow zero-copy profile. We accept the read-only bit, but
no copy flag or unknown flags. The name change records observed adoption. -/
abbrev Header.Allowed (h : Header) : Prop :=
  h.before = .fresh ∧ h.after = .used ∧ h.version = [1, 0] ∧
  h.device = [1, 0] ∧ (h.flags = 0 ∨ h.flags = 1)

structure Handoff where
  header : Header
  /-- Requested transform from the original array to the exported descriptor. -/
  plan : Exchange
  /-- Independently measured consumer view. -/
  received : Tensor
  deriving Repr

namespace Handoff

inductive Error
  | header
  | delivery (err : Exchange.Error)
  | plan (err : Exchange.Error)
  deriving Repr, DecidableEq

private def full (a : Axis) : Slice := ⟨0, a.extent, 1⟩

/-- Compare the actual capsule to the actual receiver with the identity transform. -/
def delivery (h : Handoff) : Exchange :=
  let t := h.plan.candidate
  ⟨t, h.received, h.plan.capacity, t.view.axes.map full, List.range t.view.axes.length⟩

private theorem full_crop (ax : List Axis) :
    Slice.sliced ax (ax.map full) = ax ∧ Slice.shift ax (ax.map full) = 0 := by
  induction ax with
  | nil => exact ⟨rfl, rfl⟩
  | cons a ax ih => simp [Slice.sliced, Slice.shift, full, ih.1, ih.2]

theorem delivery_expected (h : Handoff) : h.delivery.expected = h.plan.candidate.view := by
  obtain ⟨axes, shift⟩ := full_crop h.plan.candidate.view.axes
  simp [delivery, Exchange.expected, Exchange.sliced, View.crop, View.transpose,
        axes, shift, gather_range]

/-- Diagnose the wire first. Only a successful delivery can support a claim
that a stale export reached the consumer. -/
def check (h : Handoff) : Option Error :=
  if h.header.Allowed then
    match h.delivery.check with
    | some e => some (.delivery e)
    | none => h.plan.check.map Error.plan
  else some .header

def Agrees (h : Handoff) : Prop :=
  h.header.Allowed ∧ h.delivery.Agrees ∧ h.plan.Agrees

theorem check_iff (h : Handoff) : h.check = none ↔ h.Agrees := by
  rw [Agrees, ← Exchange.check_iff, ← Exchange.check_iff]
  unfold check
  split
  · rename_i valid
    rw [and_iff_right valid]
    cases h.delivery.check <;> simp
  · rename_i invalid
    simp [invalid]

theorem delivered {h : Handoff} (d : h.delivery.check = none) :
    h.plan.candidate.view.Same h.received.view := by
  have same := ((Exchange.check_iff _).mp d).2.2.2.2.2
  rw [h.delivery_expected] at same
  exact same

/-- For any selected coordinate the original, capsule and consumer agree.
This compares each byte on an arbitrary shared snapshot, even if two
different elements happen to contain identical values. -/
def SameReads (h : Handoff) : Prop :=
  ∀ i : Coord, fits h.plan.sliced.axes i →
    let src := Slice.source h.plan.slices i
    let out := gather h.plan.order i
    fits h.plan.source.dimensions src ∧
    fits h.plan.candidate.dimensions out ∧ fits h.received.dimensions out ∧
    h.plan.source.address src = h.plan.candidate.address out ∧
    h.plan.candidate.address out = h.received.address out ∧
    ∀ k : Fin h.plan.source.dtype.width,
      0 ≤ h.received.address out + k.val ∧
      h.received.address out + k.val < (h.plan.capacity : Int) ∧
      ∀ memory : Int → UInt8,
        memory (h.plan.source.address src + k.val) = memory (h.received.address out + k.val)

theorem same_reads {h : Handoff} (ok : h.check = none) : h.SameReads := by
  obtain ⟨_, deliveryOK, planOK⟩ := (h.check_iff).mp ok
  obtain ⟨shape, _, addresses⟩ := delivered ((Exchange.check_iff _).mpr deliveryOK)
  intro i hi
  obtain ⟨src, out, eq⟩ := Exchange.every_read ((Exchange.check_iff _).mpr planOK) hi
  have recv := (shape_fits shape (gather h.plan.order i)) ▸ out
  have addr := addresses _ out
  simp only [Tensor.fits_eq, Tensor.address_eq] at src out recv eq addr
  obtain ⟨lo, high⟩ := ((Tensor.check_iff _ _).mp planOK.1).2 _ src
  refine ⟨src, out, recv, eq.symm, addr, ?_⟩
  intro k
  rw [← addr, eq]
  exact ⟨by omega, by omega, fun _ => rfl⟩

/-- A plan error at an address reached the consumer unchanged. -/
def Stale (h : Handoff) (i : Coord) : Prop :=
  fits h.plan.expected.axes i ∧ fits h.plan.candidate.view.axes i ∧
  fits h.received.view.axes i ∧
  h.plan.expected.address i ≠ h.plan.candidate.view.address i ∧
  h.plan.candidate.view.address i = h.received.view.address i

theorem stale {h : Handoff} {i : Coord} (bad : h.check = some (.plan (.address i))) :
    h.Stale i := by
  unfold check at bad
  split at bad
  · cases wire : h.delivery.check with
    | some _ => simp [wire] at bad
    | none =>
      cases plan : h.plan.check with
      | none => simp [wire, plan] at bad
      | some e =>
        simp [wire, plan] at bad
        subst e
        obtain ⟨expected, output, diff⟩ := Exchange.witness plan
        obtain ⟨shape, _, eq⟩ := delivered wire
        exact ⟨expected, output, (shape_fits shape i) ▸ output, diff, eq i output⟩
  · cases bad

theorem changed {h : Handoff} {i : Coord} (bad : h.check = some (.delivery (.address i))) :
    fits h.plan.candidate.view.axes i ∧ fits h.received.view.axes i ∧
    h.plan.candidate.view.address i ≠ h.received.view.address i := by
  unfold check at bad
  split at bad
  · cases wire : h.delivery.check with
    | some e =>
      simp [wire] at bad
      subst e
      have result := Exchange.witness wire
      rw [h.delivery_expected] at result
      exact result
    | none => cases plan : h.plan.check <;> simp [wire, plan] at bad
  · cases bad

end Handoff
end DLPack
