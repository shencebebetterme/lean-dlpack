-- request-sha256 7ed374d628a80a060724d1514293ad15272a773ed92fe0330c70dba515328404
import DLPack
open DLPack
namespace Evidence
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def transfer : Handoff :=
  ⟨⟨.fresh, .used, [1, 0], [1, 0], 0⟩, ⟨⟨⟨0, 16, 1⟩, [⟨6, 6⟩, ⟨6, 1⟩], 0, 0⟩, ⟨⟨0, 16, 1⟩, [⟨3, -2⟩, ⟨3, 12⟩], 22, 0⟩, 72, [⟨1, 3, 2⟩, ⟨5, 3, -2⟩], [1, 0]⟩, ⟨⟨0, 16, 1⟩, [⟨3, -2⟩, ⟨3, 12⟩], 22, 0⟩⟩
theorem decision : transfer.check = none := by decide +kernel
theorem agreed : transfer.Agrees := transfer.check_iff.mp decision
theorem allReads : transfer.SameReads := Handoff.same_reads decision
#print axioms allReads

def accepted : Bool := transfer.check.isNone
theorem verdict : accepted = true := by decide +kernel
#print axioms verdict

#print axioms decision
end Evidence

example : Evidence.accepted = true := Evidence.verdict
