import Proof.K.BlockExport.Inventory

set_option autoImplicit false

namespace VLean.K.ExportCore

/-- Exercise the guard on the decoded candidate, and confirm that all sixteen
grouped provider registers are present. -/
def checkBlockAddressesConcrete : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  let grouped := routes.filter (fun route => BlockExport.blockMemberAir route.air)
  unless grouped.length == 16 do
    throw (IO.userError "Expected sixteen grouped block-member provider routes")
  for route in grouped do
    let some air := key.circuit.airs.find? (fun air => air.id == route.air)
      | throw (IO.userError s!"Missing AIR {route.air}")
    unless decide (air.interactions[route.register]? = some route.provider) do
      throw (IO.userError s!"Missing provider at AIR {route.air}, register {route.register}")
    unless BlockExport.checkAddress air route do
      throw (IO.userError s!"Address compression mismatch at AIR {route.air}, provider register {route.register}")
  unless checkBlockAddresses key do
    throw (IO.userError "K grouped block-member address compression guard failed")
  IO.println "Matched all sixteen grouped block-member providers and their address compression registers"

end VLean.K.ExportCore
