import DLPack.Layout

/-!
A complete comparison of two affine address maps. The origin detects a
base-address difference. Otherwise only basis vectors on nonsingleton
axes matter. A failing comparison returns a coordinate to replay.
-/

namespace DLPack

theorem shape_fits {ax bx : List Axis} (h : shape ax = shape bx) (ix : Coord) :
    fits ax ix = fits bx ix := by
  unfold shape at h
  induction ax generalizing bx ix with
  | nil => cases bx <;> simp_all
  | cons a ax ih =>
    cases bx with
    | nil => simp at h
    | cons b bx =>
      simp at h
      cases ix <;> simp [fits, h.1, ih h.2]

theorem zeros_eq {ax bx : List Axis} (h : shape ax = shape bx) : zero ax = zero bx := by
  have hx := congrArg (List.map (fun _ : Nat => 0)) h
  simpa [shape, zero, Function.comp_def] using hx

/-- If all relevant strides agree, return none. Only called with equal shapes. -/
def basis? : List Axis → List Axis → Option Coord
  | a :: ax, b :: bx =>
    if 1 < a.extent ∧ a.stride ≠ b.stride then some (1 :: zero ax)
    else (basis? ax bx).map (0 :: ·)
  | _, _ => none

theorem basis_none {ax bx : List Axis} {ix : Coord} (hs : shape ax = shape bx)
    (h : basis? ax bx = none) (hf : fits ax ix) :
    displacement ax ix = displacement bx ix := by
  unfold shape at hs
  induction ax generalizing bx ix with
  | nil => cases bx <;> simp_all
  | cons a ax ih =>
    cases bx with
    | nil => simp at hs
    | cons b bx =>
      cases ix with
      | nil => simp [fits] at hf
      | cons i ix =>
        simp at hs
        simp [fits] at hf
        simp only [basis?] at h
        split at h
        · contradiction
        · rename_i he
          simp at h
          simp only [displacement, ih hs.2 h hf.2]
          by_cases e : a.stride = b.stride
          · rw [e]
          · have hi : i = 0 := by omega
            simp [hi]

theorem basis_witness {ax bx : List Axis} {ix : Coord} (hs : shape ax = shape bx)
    (occ : occupied ax) (h : basis? ax bx = some ix) :
    fits ax ix ∧ displacement ax ix ≠ displacement bx ix := by
  induction ax generalizing bx ix with
  | nil => simp [basis?] at h
  | cons a ax ih =>
    cases bx with
    | nil => simp [basis?] at h
    | cons b bx =>
      have ht : shape ax = shape bx := (List.cons.inj hs).2
      have hop : occupied ax := (Bool.and_eq_true _ _ |>.mp occ).2
      have hap : 0 < a.extent := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp occ).1
      simp only [basis?] at h
      split at h
      · rename_i he
        cases h
        have dz : displacement bx (zero ax) = 0 := by rw [zeros_eq ht, displacement_zero]
        simp [fits, he.1, fits_zero hop, displacement, dz, he.2]
      · obtain ⟨js, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨fit, diff⟩ := ih ht hop hj
        simp [fits, hap, fit, displacement, diff]

namespace View

/-- Candidates must name the same allocation with the same element type.
    This predicate concerns addresses, independent of stored values. -/
def Same (u v : View) : Prop :=
  shape u.axes = shape v.axes ∧ u.width = v.width ∧
    ∀ ix, fits u.axes ix → u.address ix = v.address ix

def difference? (u v : View) : Option Coord :=
  if occupied u.axes then
    if u.start ≠ v.start then some (zero u.axes)
    else basis? u.axes v.axes
  else none

theorem difference_witness {u v : View} {ix : Coord} (hs : shape u.axes = shape v.axes)
    (h : u.difference? v = some ix) :
    fits u.axes ix ∧ fits v.axes ix ∧ u.address ix ≠ v.address ix := by
  unfold difference? at h
  split at h
  · rename_i occ
    split at h
    · rename_i starts
      cases h
      have dz : displacement v.axes (zero u.axes) = 0 := by rw [zeros_eq hs, displacement_zero]
      simp [← shape_fits hs, fits_zero occ, address, dz, starts]
    · rename_i starts
      obtain ⟨hf, diff⟩ := basis_witness hs occ h
      refine ⟨hf, (shape_fits hs ix) ▸ hf, ?_⟩
      unfold address
      omega
  · contradiction

def same (u v : View) : Bool :=
  decide (shape u.axes = shape v.axes ∧ u.width = v.width) && (u.difference? v).isNone

theorem same_iff (u v : View) : u.same v ↔ u.Same v := by
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨hs, hw⟩, hn⟩
    refine ⟨hs, hw, ?_⟩
    intro ix hf
    simp only [difference?, fits_occupied hf, ↓reduceIte] at hn
    split at hn
    · contradiction
    · rename_i starts
      have e := basis_none hs hn hf
      unfold address
      omega
  · rintro ⟨hs, hw, h⟩
    refine ⟨⟨hs, hw⟩, ?_⟩
    cases e : u.difference? v with
    | none => rfl
    | some ix =>
      obtain ⟨hf, _, diff⟩ := difference_witness hs e
      exact False.elim (diff (h ix hf))

/-- If the candidate uses exactly these addresses, any read-only byte
    snapshot produces the same result. This requires no sample data. -/
theorem reads_equal {u v : View} (ok : u.same v) {ix : Coord} (hf : fits u.axes ix)
    (memory : Int → UInt8) (k : Fin u.width) :
    memory (u.address ix + k.val) = memory (v.address ix + k.val) := by
  rw [((same_iff u v).mp ok).2.2 ix hf]

end View
end DLPack
