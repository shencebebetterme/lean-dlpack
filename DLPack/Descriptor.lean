import DLPack.Slice

/-!
A byte-addressable CPU profile of DLPack v1.4. Inputs here are already
decoded. In particular, the adapter checks that shape and stride arrays
have equal length before constructing a list of axes.
-/
namespace DLPack

structure DType where
  code : Nat
  bits : Nat
  lanes : Nat
  deriving Repr, DecidableEq

namespace DType

/-- Permitted (DLDataTypeCode, bits per lane) combinations in this profile. -/
def formats : List (Nat × Nat) :=
  [(0,8), (0,16), (0,32), (0,64), (1,8), (1,16), (1,32), (1,64),
   (2,16), (2,32), (2,64), (4,16), (5,32), (5,64), (5,128), (6,8),
   (7,8), (8,8), (9,8), (10,8), (11,8), (12,8), (13,8), (14,8), (18,32)]

def valid (t : DType) : Bool :=
  decide ((t.code, t.bits) ∈ formats ∧ 0 < t.lanes ∧ t.lanes < 65536)

def width (t : DType) : Nat := (t.bits / 8) * t.lanes

theorem width_exact {t : DType} (h : t.valid) :
    0 < t.width ∧ 8 * t.width = t.bits * t.lanes := by
  obtain ⟨hm, hl, _⟩ := of_decide_eq_true h
  have he : 0 < t.bits / 8 ∧ 8 * (t.bits / 8) = t.bits := by
    simp [formats] at hm
    omega
  unfold width
  exact ⟨Nat.mul_pos he.1 hl, by rw [← Nat.mul_assoc, he.2]⟩

end DType

/-- `dataOffset` is the byte distance from an externally established buffer
    base to the data pointer. DLPack's own `byteOffset` is then added once. -/
structure Tensor where
  dtype : DType
  dimensions : List Axis
  dataOffset : Nat
  byteOffset : Nat
  deriving Repr

inductive Fault
  | dtype
  | shape
  | stride
  | extent
  | data
  | offset
  | access (index : Coord)
  deriving Repr, DecidableEq

namespace Tensor

def view (t : Tensor) : View :=
  View.fromElements t.dimensions t.dataOffset t.byteOffset t.dtype.width

def validLengths (t : Tensor) : Bool :=
  t.dimensions.all (fun a => decide (a.extent < 2^63))

def validStrides (t : Tensor) : Bool :=
  t.dimensions.all (fun a => decide (-(2^63) ≤ a.stride ∧ a.stride < 2^63))

def check (t : Tensor) (capacity : Nat) : Option Fault :=
  if !t.dtype.valid then some .dtype
  else if !t.validLengths then some .shape
  else if !t.validStrides then some .stride
  else if capacity ≥ 2^64 then some .extent
  else if capacity < t.dataOffset then some .data
  else if t.byteOffset ≥ 2^64 then some .offset
  else (t.view.outside? capacity).map Fault.access

def WellFormed (t : Tensor) (capacity : Nat) : Prop :=
  t.dtype.valid ∧ t.validLengths ∧ t.validStrides ∧ capacity < 2^64 ∧
    t.dataOffset ≤ capacity ∧ t.byteOffset < 2^64

/-- Independent formula in the producer's element units. -/
def address (t : Tensor) (ix : Coord) : Int :=
  (t.dataOffset : Int) + t.byteOffset + t.dtype.width * displacement t.dimensions ix

theorem address_eq (t : Tensor) (ix : Coord) : t.view.address ix = t.address ix :=
  View.address_fromElements _ _ _ _ _

theorem fits_eq (t : Tensor) (ix : Coord) : fits t.view.axes ix = fits t.dimensions ix :=
  scale_fits _ _ _

theorem check_iff (t : Tensor) (capacity : Nat) :
    t.check capacity = none ↔ t.WellFormed capacity ∧
    ∀ ix, fits t.dimensions ix → 0 ≤ t.address ix ∧ t.address ix + t.dtype.width ≤ capacity := by
  have hs : t.view.Safe capacity ↔
      ∀ ix, fits t.dimensions ix → 0 ≤ t.address ix ∧ t.address ix + t.dtype.width ≤ capacity := by
    simp only [View.Safe, fits_eq, View.Inside, address_eq]
    rfl
  rw [← hs, ← View.accepted_iff]
  simp [check, WellFormed, and_assoc]
  cases t.view.outside? capacity <;> simp <;> grind

theorem access_witness {t : Tensor} {capacity : Nat} {ix : Coord}
    (h : t.check capacity = some (.access ix)) :
    fits t.dimensions ix ∧
    (t.address ix < 0 ∨ (capacity : Int) < t.address ix + t.dtype.width) := by
  unfold check at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  obtain ⟨hf, hout⟩ := View.outside_witness hj
  refine ⟨(t.fits_eq ix) ▸ hf, ?_⟩
  unfold View.Inside at hout
  have hw : t.view.width = t.dtype.width := rfl
  rw [address_eq, hw] at hout
  omega

end Tensor
end DLPack
