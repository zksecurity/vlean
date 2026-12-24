import Proof.K.ExportCore
import Proof.K.ExportCore.SetupReplay

#print axioms VLean.K.ExportCore.inventory_at
#print axioms VLean.K.ExportCore.provider_of_request
#print axioms VLean.K.ExportCore.ProviderRow.core_hash
#print axioms VLean.K.ExportCore.coreRequestsLogged_of_evaluate
#print axioms VLean.K.ExportCore.coreRequestsLogged_of_checked
#print axioms VLean.K.ExportCore.SetupLogged.of_replay

/-- Run with `lake env lean --run Proof/K/ExportCore/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw (IO.userError "K candidate key failed checked decoding")
  unless VLean.K.ExportCore.checkInventory key do
    throw (IO.userError "K ExportCore or JudgmentExport inventory changed")
  for route in VLean.K.ExportCore.routes do
    let some air := key.circuit.airs[route.air]?
      | throw (IO.userError s!"Missing K provider AIR {route.air}")
    unless decide (air.interactions[route.register]? = some route.provider) do
      throw (IO.userError s!"Missing K provider at AIR {route.air}, register {route.register}")
  unless VLean.K.ExportCore.checkSetupLayout do
    throw (IO.userError "K CORE setup layout changed")
  IO.println s!"Matched {VLean.K.ExportCore.routes.length} local provider registers and all export-core bus interactions in the checked K candidate key"
  IO.println "Matched the CORE header and all twelve quotient CORE edges in the generated setup DAG"
