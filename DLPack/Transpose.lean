import DLPack.Compare

/-!
The result of a transpose has source axis `p[j]` at output position `j`.
Reordering axes and indices together preserves every affine read. We use
permutations of (axis, index) pairs to keep equal-length axes distinct.
-/
namespace DLPack

def gather (p : List Nat) (xs : List α) := p.filterMap (xs[·]?)

def validOrder (p : List Nat) (rank : Nat) : Bool :=
  decide (p.Perm (List.range rank))

theorem gather_range (xs : List α) : gather (List.range xs.length) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold gather at *
    simp [List.range_succ_eq_map, List.filterMap_map, Function.comp_def, ih]

theorem gather_perm {p : List Nat} {xs : List α} (h : validOrder p xs.length) :
    (gather p xs).Perm xs := by
  have hp : p.Perm (List.range xs.length) := of_decide_eq_true h
  have g := hp.filterMap (xs[·]?)
  rw [show (List.range xs.length).filterMap (xs[·]?) = xs from gather_range xs] at g
  exact g

theorem gather_map (p : List Nat) (f : α → β) (xs : List α) :
    gather p (xs.map f) = (gather p xs).map f := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    unfold gather at *
    simp only [List.getElem?_map] at ih
    simp [List.filterMap_cons, List.getElem?_map, ih]
    cases xs[i]? <;> simp

private def inAxis (r : Axis × Nat) : Bool := decide (r.2 < r.1.extent)

private theorem paired (ps : List (Axis × Nat)) :
    fits (ps.map Prod.fst) (ps.map Prod.snd) = ps.all inAxis := by
  induction ps <;> simp_all [fits, inAxis]

private theorem paired_displacement {ps qs : List (Axis × Nat)} (h : ps.Perm qs) :
    displacement (ps.map Prod.fst) (ps.map Prod.snd) =
    displacement (qs.map Prod.fst) (qs.map Prod.snd) := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [displacement, ih]
  | swap x y ps => simp [displacement]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem fits_length {ax : List Axis} {ix : Coord} (h : fits ax ix) :
    ax.length = ix.length := by
  induction ax generalizing ix with
  | nil => cases ix <;> simp_all [fits]
  | cons a ax ih =>
    cases ix with
    | nil => simp [fits] at h
    | cons i ix =>
      simp [fits] at h
      simp [ih h.2]

theorem gather_address {ax : List Axis} {ix : Coord} {p : List Nat}
    (hp : validOrder p ax.length) (hf : fits ax ix) :
    fits (gather p ax) (gather p ix) ∧
    displacement (gather p ax) (gather p ix) = displacement ax ix := by
  have e := fits_length hf
  have ha := List.map_fst_zip (Nat.le_of_eq e)
  have hi := List.map_snd_zip (Nat.le_of_eq e.symm)
  have h : validOrder p (ax.zip ix).length := by simpa [← e] using hp
  have hg := gather_perm h
  have eq := paired_displacement hg
  have valid : fits ((gather p (ax.zip ix)).map Prod.fst)
      ((gather p (ax.zip ix)).map Prod.snd) := by
    rw [paired, hg.all_eq, ← paired, ha, hi]
    exact hf
  rw [← gather_map, ← gather_map, ha, hi] at eq valid
  exact ⟨valid, eq⟩

namespace View

def transpose (v : View) (p : List Nat) : View :=
  {v with axes := gather p v.axes}

theorem transpose_read {v : View} {p : List Nat} {ix : Coord}
    (hp : validOrder p v.axes.length) (hf : fits v.axes ix) :
    fits (v.transpose p).axes (gather p ix) ∧
    (v.transpose p).address (gather p ix) = v.address ix := by
  obtain ⟨h, e⟩ := gather_address hp hf
  exact ⟨h, congrArg (v.start + ·) e⟩

/-- Relate every source read to a candidate accepted by the compare command. -/
theorem transpose_compare {v candidate : View} {p : List Nat} {ix : Coord}
    (hp : validOrder p v.axes.length) (hf : fits v.axes ix)
    (ok : (v.transpose p).same candidate) :
    fits candidate.axes (gather p ix) ∧
    candidate.address (gather p ix) = v.address ix := by
  obtain ⟨h, e⟩ := transpose_read hp hf
  obtain ⟨hs, _, eq⟩ := (same_iff _ _).mp ok
  exact ⟨(shape_fits hs _) ▸ h, (eq _ h).symm.trans e⟩

end View
end DLPack
