import DLPack.Transpose

/-!
Normalized strided slices. Each axis selects `first + i * step` for
`0 ≤ i < count`. These are explicit indices, with no Python-style clipping.
-/

namespace DLPack

structure Slice where
  first : Nat
  count : Nat
  step : Int
  deriving Repr

namespace Slice

def travel (s : Slice) : Axis := ⟨s.count, s.step⟩

def coord (s : Slice) (i : Nat) : Int := s.first + s.step * i

def allowed (s : Slice) (a : Axis) : Bool :=
  decide (s.step ≠ 0) &&
    if s.count = 0 then decide (s.first ≤ a.extent)
    else decide (0 ≤ s.coord (low s.travel) ∧ s.coord (high s.travel) < a.extent)

theorem coord_bounds {s : Slice} {a : Axis} {i : Nat} (ok : s.allowed a) (h : i < s.count) :
    0 ≤ s.coord i ∧ s.coord i < a.extent := by
  have count : s.count ≠ 0 := by omega
  simp [allowed, count, coord] at ok
  have hs := axis_bounds (a := s.travel) h
  change s.step * low s.travel ≤ s.step * i ∧ s.step * i ≤ s.step * high s.travel at hs
  unfold coord
  have bounds := of_decide_eq_true ok.2
  omega

/-- Check each source axis once, including if some other axis is empty. -/
def valid : List Axis → List Slice → Bool
  | [], [] => true
  | a :: ax, s :: ss => s.allowed a && valid ax ss
  | _, _ => false

def sliced : List Axis → List Slice → List Axis
  | a :: ax, s :: ss => ⟨s.count, a.stride * s.step⟩ :: sliced ax ss
  | _, _ => []

def shift : List Axis → List Slice → Int
  | a :: ax, s :: ss => a.stride * s.first + shift ax ss
  | _, _ => 0

def source : List Slice → Coord → Coord
  | s :: ss, i :: ix => (s.coord i).toNat :: source ss ix
  | _, _ => []

theorem correspondence {ax : List Axis} {ss : List Slice} {ix : Coord}
    (ok : valid ax ss) (hf : fits (sliced ax ss) ix) :
    fits ax (source ss ix) ∧
    displacement ax (source ss ix) = shift ax ss + displacement (sliced ax ss) ix := by
  induction ax generalizing ss ix with
  | nil =>
    cases ss <;> cases ix <;> simp_all [valid, fits, sliced, source, shift, displacement]
  | cons a ax ih =>
    cases ss with
    | nil => simp [valid] at ok
    | cons s ss =>
      cases ix with
      | nil => simp [sliced, fits] at hf
      | cons i ix =>
        simp [valid] at ok
        simp [sliced, fits] at hf
        obtain ⟨hf', he⟩ := ih ok.2 hf.2
        have hi := coord_bounds ok.1 hf.1
        constructor
        · simp [source, fits, hf']
          omega
        · simp only [source, displacement, shift, sliced, he, Int.toNat_of_nonneg hi.1]
          rw [coord, Int.mul_add, ← Int.mul_assoc]
          omega

end Slice

namespace View

def crop (v : View) (ss : List Slice) : View :=
  {v with axes := Slice.sliced v.axes ss, start := v.start + Slice.shift v.axes ss}

theorem crop_read {v : View} {ss : List Slice} {ix : Coord}
    (ok : Slice.valid v.axes ss) (hf : fits (v.crop ss).axes ix) :
    fits v.axes (Slice.source ss ix) ∧
    (v.crop ss).address ix = v.address (Slice.source ss ix) := by
  obtain ⟨hf', he⟩ := Slice.correspondence ok hf
  refine ⟨hf', ?_⟩
  simp only [address, crop, he, Int.add_assoc]

theorem crop_safe {v : View} {ss : List Slice} {capacity : Nat}
    (h : v.Safe capacity) (ok : Slice.valid v.axes ss) :
    (v.crop ss).Safe capacity := by
  intro ix hf
  obtain ⟨hf', he⟩ := crop_read ok hf
  unfold Inside
  rw [he]
  exact h _ hf'

/-- A validated candidate reads the original byte at every transformed index. -/
theorem crop_transpose_compare {v candidate : View} {ss : List Slice}
    {p : List Nat} {ix : Coord}
    (sliceOK : Slice.valid v.axes ss) (hp : validOrder p (v.crop ss).axes.length)
    (hf : fits (v.crop ss).axes ix) (ok : ((v.crop ss).transpose p).same candidate) :
    fits v.axes (Slice.source ss ix) ∧ fits candidate.axes (gather p ix) ∧
    candidate.address (gather p ix) = v.address (Slice.source ss ix) := by
  obtain ⟨hi, he⟩ := crop_read sliceOK hf
  obtain ⟨hj, hj'⟩ := transpose_compare hp hf ok
  exact ⟨hi, hj, hj'.trans he⟩

end View
end DLPack
