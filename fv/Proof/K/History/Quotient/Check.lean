import Proof.K.History.Quotient
import Proof.K.CandidateSlots

open VLean.K

#print axioms History.Quotient.span_request
#print axioms History.Quotient.quotient_at
#print axioms History.Quotient.declared_of_mem
#print axioms History.Locality.quotientStep
#print axioms History.Batch.quotient_admission
#print axioms History.Batch.Package.quotient_reuse
#print axioms History.Batch.quotient_step
#print axioms History.Batch.stepAt_of_grouped

/-- Run with `lake env lean --run Proof/K/History/Quotient/Check.lean`. The
static premises hold on the candidate key, and each of the four span
requests is needed. -/
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "Checked K candidate circuit did not decode")
  unless History.Quotient.checkSpans key do
    throw (IO.userError "Quotient admission spans did not match the candidate circuit")
  for i in ([0, 1, 2, 3] : List (Fin 4)) do
    if History.Quotient.checkSpans (History.Quotient.dropSpan key i) then
      throw (IO.userError s!"Accepted quotient selector {i} without its span request")
  unless Point.Quotient.checkInventory key do
    throw (IO.userError "Quotient admission rows did not match the candidate circuit")
  unless History.Completed.checkPoints key && History.Completed.checkStages key &&
      Spans.checkInventory key && GroupedExport.checkInventory key do
    throw (IO.userError "Package member checks did not match the candidate circuit")
  IO.println "Matched the four quotient admission spans and the package member checks"
