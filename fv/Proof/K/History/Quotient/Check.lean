import Proof.K.History.Quotient

open VLean.K

#print axioms History.Quotient.span_request
#print axioms History.Quotient.quotient_at
#print axioms History.Quotient.declared_of_mem
#print axioms History.Locality.quotientStep
#print axioms History.Batch.quotient_admission
#print axioms History.Batch.Package.quotient_reuse
#print axioms History.Batch.quotient_step
#print axioms History.Batch.stepAt_of_grouped

/-- Test the production spans and require each selector's request. -/
def VLean.K.History.Quotient.checkConcrete (key : VLean.Swirl.OracleCircuit) : IO Unit := do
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
