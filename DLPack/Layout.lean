import Std

/-!
Exact ranges of signed affine tensor layouts. All distances in the internal
model are in bytes. No proof depends on enumerating tensor elements.
-/

namespace DLPack

abbrev Coord := List Nat

structure Axis where
  extent : Nat
  stride : Int
  deriving Repr, DecidableEq

/-- A coordinate must have exactly one in-range component per axis. -/
def fits : List Axis → Coord → Bool
  | [], [] => true
  | a :: ax, i :: ix => decide (i < a.extent) && fits ax ix
  | _, _ => false

def shape (ax : List Axis) : List Nat := ax.map Axis.extent

def occupied (ax : List Axis) : Bool := ax.all (fun a => decide (0 < a.extent))

/-- Total for computation. The specification only observes valid coordinates. -/
def displacement : List Axis → Coord → Int
  | a :: ax, i :: ix => a.stride * i + displacement ax ix
  | _, _ => 0

theorem fits_occupied {ax : List Axis} {ix : Coord} (h : fits ax ix) : occupied ax := by
  unfold occupied
  induction ax generalizing ix with
  | nil => simp
  | cons a ax ih =>
    cases ix with
    | nil => simp [fits] at h
    | cons i ix =>
      simp [fits] at h
      exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (by omega : 0 < a.extent), ih h.2⟩

/-- A valid coordinate exists exactly when all extents are positive.
    This includes the scalar, whose unique coordinate is the empty list. -/
theorem fits_map {ax : List Axis} {f : Axis → Nat} (h : occupied ax)
    (hf : ∀ a : Axis, 0 < a.extent → f a < a.extent) : fits ax (ax.map f) := by
  unfold occupied at h
  induction ax with
  | nil => rfl
  | cons a ax ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [fits, hf a h.1, ih h.2]

def zero (ax : List Axis) : Coord := ax.map (fun _ => 0)

theorem fits_zero {ax : List Axis} (h : occupied ax) : fits ax (zero ax) :=
  fits_map h (by intro a ha; exact ha)

@[simp] theorem displacement_zero (ax : List Axis) : displacement ax (zero ax) = 0 := by
  unfold zero
  induction ax <;> simp_all [displacement]

theorem occupied_iff (ax : List Axis) : occupied ax ↔ ∃ ix, fits ax ix :=
  ⟨fun h => ⟨_, fits_zero h⟩, fun ⟨_, h⟩ => fits_occupied h⟩

def low (a : Axis) : Nat := if a.stride < 0 then a.extent - 1 else 0

def high (a : Axis) : Nat := if a.stride < 0 then 0 else a.extent - 1

theorem low_fits {ax : List Axis} (h : occupied ax) : fits ax (ax.map low) :=
  fits_map h (by intro a ha; unfold low; split <;> omega)

theorem high_fits {ax : List Axis} (h : occupied ax) : fits ax (ax.map high) :=
  fits_map h (by intro a ha; unfold high; split <;> omega)

theorem axis_bounds {a : Axis} {i : Nat} (h : i < a.extent) :
    a.stride * low a ≤ a.stride * i ∧ a.stride * i ≤ a.stride * high a := by
  have e : (i : Int) ≤ ((a.extent - 1 : Nat) : Int) := by omega
  unfold low high
  split
  · exact ⟨Int.mul_le_mul_of_nonpos_left (by omega) e,
      Int.mul_le_mul_of_nonpos_left (by omega) (by omega)⟩
  · exact ⟨Int.mul_le_mul_of_nonneg_left (by omega) (by omega),
      Int.mul_le_mul_of_nonneg_left e (by omega)⟩

theorem corners_bound {ax : List Axis} {ix : Coord} (h : fits ax ix) :
    displacement ax (ax.map low) ≤ displacement ax ix ∧
    displacement ax ix ≤ displacement ax (ax.map high) := by
  induction ax generalizing ix with
  | nil => simp [displacement]
  | cons a ax ih =>
    cases ix with
    | nil => simp [fits] at h
    | cons i ix =>
      simp [fits] at h
      have ha := axis_bounds h.1
      have ht := ih h.2
      simp only [List.map_cons, displacement]
      omega

/-- Turn DLPack element strides into signed byte strides once. -/
def scale (width : Nat) (a : Axis) : Axis :=
  {a with stride := width * a.stride}

theorem scale_fits (width : Nat) (ax : List Axis) (ix : Coord) :
    fits (ax.map (scale width)) ix = fits ax ix := by
  induction ax generalizing ix <;> cases ix <;> simp_all [fits, scale]

theorem scale_displacement (width : Nat) (ax : List Axis) (ix : Coord) :
    displacement (ax.map (scale width)) ix = width * displacement ax ix := by
  induction ax generalizing ix <;> cases ix <;>
    simp_all [displacement, scale, Int.mul_add, Int.mul_assoc]

structure View where
  axes : List Axis
  start : Int
  width : Nat
  deriving Repr

namespace View

/-- The input strides in this constructor are in elements. -/
def fromElements (ax : List Axis) (dataOffset byteOffset width : Nat) : View :=
  ⟨ax.map (scale width), (dataOffset : Int) + byteOffset, width⟩

def address (v : View) (ix : Coord) : Int := v.start + displacement v.axes ix

theorem address_fromElements (ax : List Axis) (dataOffset byteOffset width : Nat) (ix : Coord) :
    (fromElements ax dataOffset byteOffset width).address ix =
      (dataOffset : Int) + byteOffset + width * displacement ax ix := by
  simp [address, fromElements, scale_displacement]

def first (v : View) : Int := v.address (v.axes.map low)
def limit (v : View) : Int := v.address (v.axes.map high) + v.width

def Inside (v : View) (capacity : Nat) (ix : Coord) : Prop :=
  0 ≤ v.address ix ∧ v.address ix + v.width ≤ capacity

def Safe (v : View) (capacity : Nat) : Prop :=
  ∀ ix, fits v.axes ix → v.Inside capacity ix

/-- Exact half-open hull when the view has elements. The hull can have holes. -/
theorem span {v : View} {ix : Coord} (h : fits v.axes ix) :
    v.first ≤ v.address ix ∧ v.address ix + v.width ≤ v.limit := by
  have h' := corners_bound h
  unfold first limit address
  omega

theorem safe_iff (v : View) (capacity : Nat) :
    v.Safe capacity ↔ (occupied v.axes → 0 ≤ v.first ∧ v.limit ≤ capacity) := by
  constructor
  · intro h occ
    exact ⟨(h _ (low_fits occ)).1, (h _ (high_fits occ)).2⟩
  · intro h ix valid
    have he := h (fits_occupied valid)
    have hs := span valid
    unfold Inside
    omega

/-- An invalid layout always has a concrete bad index. Prefer the lower edge. -/
def outside? (v : View) (capacity : Nat) : Option Coord :=
  if occupied v.axes then
    if v.first < 0 then some (v.axes.map low)
    else if (capacity : Int) < v.limit then some (v.axes.map high)
    else none
  else none

theorem accepted_iff (v : View) (capacity : Nat) :
    v.outside? capacity = none ↔ v.Safe capacity := by
  rw [safe_iff]
  unfold outside?
  split
  · rename_i h
    split
    · simp [h]; omega
    · split <;> simp [h] <;> omega
  · rename_i h
    simp [h]

theorem outside_witness {v : View} {capacity : Nat} {ix : Coord}
    (h : v.outside? capacity = some ix) :
    fits v.axes ix ∧ ¬ v.Inside capacity ix := by
  unfold outside? at h
  split at h
  · rename_i occ
    split at h
    · rename_i hneg
      cases h
      refine ⟨low_fits occ, fun bound => ?_⟩
      exact Int.not_le_of_gt hneg bound.1
    · split at h
      · rename_i hlarge
        cases h
        refine ⟨high_fits occ, fun bound => ?_⟩
        exact Int.not_le_of_gt hlarge bound.2
      · contradiction
  · contradiction

end View
end DLPack
