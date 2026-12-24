import Proof.K.History.Completed

open VLean.K

#print axioms History.Completed.point_request
#print axioms History.Completed.span_of_stage_request
#print axioms History.Batch.Cut.last_lt_of_available

/-- Run with `lake env lean --run Proof/K/History/Completed/Check.lean`. -/
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "Checked K candidate circuit did not decode")
  unless History.Completed.checkPoints key do
    throw (IO.userError "Point admission span requests did not match the candidate circuit")
  unless History.Completed.checkStages key do
    throw (IO.userError "Staged slot span routes did not match the candidate circuit")
  unless Spans.checkInventory key do
    throw (IO.userError "AdmissionSpan inventory did not match the candidate circuit")
  IO.println "Matched point admission spans, staged slot routes, and the AdmissionSpan inventory"
