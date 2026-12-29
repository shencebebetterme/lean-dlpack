import Lean
import DLPack
import Main

#print axioms DLPack.Tensor.check_iff
#print axioms DLPack.Tensor.access_witness
#print axioms DLPack.DType.width_exact
#print axioms DLPack.View.same_iff
#print axioms DLPack.View.difference_witness
#print axioms DLPack.View.crop_transpose_compare
#print axioms DLPack.Exchange.check_iff
#print axioms DLPack.Exchange.every_read
#print axioms DLPack.Exchange.witness
#print axioms DLPack.Handoff.check_iff
#print axioms DLPack.Handoff.delivery_expected
#print axioms DLPack.Handoff.same_reads
#print axioms DLPack.Handoff.stale
#print axioms DLPack.Handoff.changed
#print axioms DLPack.Capsule.closed_iff_counts
#print axioms DLPack.Capsule.at_most_once
#print axioms DLPack.Capsule.failure_at
#print axioms DLPack.Lifetime.sound
#print axioms DLPack.Lifetime.check_iff

open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut total : Nat := 0
  let mut modules : Array Name := #[]
  for mod in header.moduleNames, data in header.moduleData do
    if mod.getRoot == `DLPack || mod == `Main then
      modules := modules.push mod
      for info in data.constants do
        if info.isAxiom then throwError "unproved declaration {info.name}"
        if info.isTheorem then
          for dep in ← collectAxioms info.name do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
              throwError "unexpected axiom {dep} in {info.name}"
          total := total + 1
  for mod in [`DLPack.Layout, `DLPack.Compare, `DLPack.Transpose, `DLPack.Slice,
      `DLPack.Capsule, `DLPack.Lifetime, `DLPack.Descriptor, `DLPack.Exchange, `DLPack.Handoff, `DLPack.Export, `DLPack, `Main] do
    unless modules.contains mod do throwError "missed module {mod}"
  if total == 0 then throwError "no theorems imported"
  logInfo m!"Checked {total} theorem dependencies including private and generated declarations"
