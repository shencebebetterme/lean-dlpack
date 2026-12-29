-- request-sha256 81f350ae5b9eb15b47315414f43217f6797d9579941a5a76bddbae216ad4b728
import DLPack
open DLPack
namespace Evidence
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def transfer : Handoff :=
  ⟨⟨.fresh, .used, [1, 0], [1, 0], 0⟩, ⟨⟨⟨0, 16, 1⟩, [⟨6, 6⟩, ⟨6, 1⟩], 0, 0⟩, ⟨⟨0, 16, 1⟩, [⟨3, 12⟩, ⟨3, -2⟩], 22, 0⟩, 72, [⟨1, 3, 2⟩, ⟨5, 3, -2⟩], [1, 0]⟩, ⟨⟨0, 16, 1⟩, [⟨3, 12⟩, ⟨3, -2⟩], 22, 0⟩⟩
theorem decision : transfer.check = some (.plan (.address [1, 0])) := by decide +kernel
def atIndex : Coord := [1, 0]
theorem witness : transfer.Stale atIndex := Handoff.stale decision
theorem offsets : transfer.plan.expected.address atIndex = 18 ∧
    transfer.plan.candidate.address atIndex = 46 ∧
    transfer.received.address atIndex = 46 := by decide +kernel
#print axioms witness
#print axioms offsets

def accepted : Bool := transfer.check.isNone
theorem verdict : accepted = false := by decide +kernel
#print axioms verdict

#print axioms decision
end Evidence

example : Evidence.accepted = false := Evidence.verdict
