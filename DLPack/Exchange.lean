import DLPack.Descriptor

/-!
Bind the source, destination, allocation and transform in a single decision.
The CLI and generated certificates both use this typed request.
-/

namespace DLPack

structure Exchange where
  source : Tensor
  candidate : Tensor
  capacity : Nat
  slices : List Slice
  order : List Nat
  deriving Repr

namespace Exchange

inductive Error
  | source (fault : Fault)
  | candidate (fault : Fault)
  | dtype
  | invalidSlice
  | permutation
  | shapeMismatch
  | address (ix : Coord)
  deriving Repr, DecidableEq

def sliced (x : Exchange) := x.source.view.crop x.slices
def expected (x : Exchange) := x.sliced.transpose x.order

def check (x : Exchange) : Option Error :=
  if let some err := x.source.check x.capacity then some (.source err)
  else if let some err := x.candidate.check x.capacity then some (.candidate err)
  else if x.source.dtype ≠ x.candidate.dtype then some .dtype
  else if !Slice.valid x.source.view.axes x.slices then some .invalidSlice
  else if !validOrder x.order x.sliced.axes.length then some .permutation
  else if shape x.expected.axes ≠ shape x.candidate.view.axes then some .shapeMismatch
  else (x.expected.difference? x.candidate.view).map Error.address

def Agrees (x : Exchange) : Prop :=
  x.source.check x.capacity = none ∧ x.candidate.check x.capacity = none ∧
  x.source.dtype = x.candidate.dtype ∧ Slice.valid x.source.view.axes x.slices ∧
  validOrder x.order x.sliced.axes.length ∧ x.expected.Same x.candidate.view

theorem check_iff (x : Exchange) : x.check = none ↔ x.Agrees := by
  have hw : x.source.dtype = x.candidate.dtype → x.expected.width = x.candidate.view.width :=
    congrArg DType.width
  unfold Agrees
  rw [← View.same_iff]
  simp only [View.same, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, check]
  cases x.source.check x.capacity <;> cases x.candidate.check x.capacity <;>
    cases x.expected.difference? x.candidate.view <;> simp <;> grind

theorem witness {x : Exchange} {ix : Coord} (h : x.check = some (.address ix)) :
    fits x.expected.axes ix ∧ fits x.candidate.view.axes ix ∧
    x.expected.address ix ≠ x.candidate.view.address ix := by
  unfold check at h
  cases hs : x.source.check x.capacity with
  | some _ => simp [hs] at h
  | none =>
    cases hc : x.candidate.check x.capacity with
    | some _ => simp [hs, hc] at h
    | none =>
      simp only [hs, hc] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      rename_i shapeOK
      obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact View.difference_witness (by simpa using shapeOK) hj

theorem every_read {x : Exchange} (pass : x.check = none) {ix : Coord} (h : fits x.sliced.axes ix) :
    fits x.source.view.axes (Slice.source x.slices ix) ∧
    fits x.candidate.view.axes (gather x.order ix) ∧
    x.candidate.view.address (gather x.order ix) =
      x.source.view.address (Slice.source x.slices ix) := by
  obtain ⟨_, _, _, hs, hp, he⟩ := (check_iff x).mp pass
  exact View.crop_transpose_compare hs hp h ((View.same_iff _ _).mpr he)

end Exchange
end DLPack
