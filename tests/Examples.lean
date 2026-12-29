import DLPack

open DLPack

def i16 : DType := ⟨0, 16, 1⟩
def reversed : Tensor := ⟨i16, [⟨2,3⟩, ⟨3,-1⟩], 0, 4⟩

example : (reversed.view.first, reversed.view.limit) = (0,12) := by decide
example : reversed.view.Safe 12 := (View.accepted_iff _ _).mp (by decide)
example : {reversed with byteOffset := 2}.check 12 = some (.access [0,2]) := by decide
example : ¬ reversed.view.Safe 11 := by rw [← View.accepted_iff]; decide

def square := View.fromElements [⟨3,3⟩, ⟨3,1⟩] 0 0 2
def transposed := square.transpose [1,0]
example : square.first = transposed.first ∧ square.limit = transposed.limit := by decide
example : transposed.difference? square = some [1,0] := by decide
example : ¬transposed.Same square := by rw [← View.same_iff]; decide

def cropped := (View.fromElements [⟨4,5⟩, ⟨5,1⟩] 0 0 4).crop [⟨1,2,2⟩,⟨4,3,-2⟩]
def target := View.fromElements [⟨3,-2⟩,⟨2,10⟩] 36 0 4
example : (cropped.transpose [1,0]).Same target := (View.same_iff _ _).mp (by decide)

/-- Neither empty views nor unused strides imply identical descriptors. -/
example : (View.fromElements [⟨0,-999⟩] 0 0 8).Same
    (View.fromElements [⟨0,0⟩] 0 80 8) := (View.same_iff _ _).mp (by decide)
example : (View.fromElements [⟨1,1⟩] 0 0 8).Same
    (View.fromElements [⟨1,-127⟩] 0 0 8) := (View.same_iff _ _).mp (by decide)

open Capsule
example : run true .fresh [.consume, .dropOwner, .deleter, .dropCapsule] = .ok .closed :=
  by decide
example : run true .fresh [.dropCapsule, .deleter, .deleter] = .failed 2 .closed :=
  by decide
example : run false .fresh [.dropCapsule] = .ok .closed := by decide
