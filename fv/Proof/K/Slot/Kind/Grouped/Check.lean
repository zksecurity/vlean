import Proof.K.Slot.Kind.Grouped
import Proof.K.GroupedExport.Inventory

/-! Executable controls on the checked generated candidate and on copies of
its AIRs with individual Slot or address registers changed. -/

set_option autoImplicit false
namespace VLean.K.Slot.Kind
open Swirl ExportCore BlockExport

private def withAir (key : OracleCircuit) (a : Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun other => if other.id == a.id then a else other } }

private def wrongHeader (a : Air) (route : Route) : Option Air := do
  let source ← addressHeader route.air route.register
  let .chain _ (.row address) _ _ _ := route.computation | none
  let (reg, it) := match source with
    | .row _ member ordinal =>
      (route.register - 6, headerInteraction route.gateCol address (.lit 3) member ordinal)
    | .setup recursor =>
      (route.register - 5, addressInteraction route.gateCol address (.setup (!recursor)))
  return { a with interactions := a.interactions.set reg it }

private def checkCandidate : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K candidate circuit did not pass checked decoding")
  unless ExportCore.checkInventory key && checkBlockAddresses key && checkGroupedSlots key &&
      GroupedExport.checkInterfaces key do
    throw (IO.userError "Grouped candidate failed a register inventory")
  let grouped := routes.filter (fun route => blockMemberAir route.air)
  unless grouped.length == 16 do
    throw (IO.userError "Expected sixteen grouped provider routes")
  for route in grouped do
    let label := s!"AIR {route.air}, provider register {route.register}"
    let some air := key.circuit.airs.find? (fun air => air.id == route.air)
      | throw (IO.userError s!"Missing {label}")
    unless decide (air.interactions[route.register]? = some route.provider) do
      throw (IO.userError s!"Missing provider at {label}")
    let some (reg, kindCol) := groupedSlotLayout route.air route.register
      | throw (IO.userError s!"Missing Slot layout for {label}")
    let request := groupedSlotRequest route kindCol
    let wrongRequest := { request with message := request.message.set 1 (.cur (kindCol + 1)) }
    let wrongSlot : Air := { air with interactions := air.interactions.set reg wrongRequest }
    if checkGroupedSlots (withAir key wrongSlot) then
      throw (IO.userError s!"Accepted wrong Slot kind column at {label}")
    let wrongZero : Air := { air with
      zeros := .mul (.cur route.gateCol) (.sub (.cur kindCol) (.lit 3)) ::
        air.zeros.filter (· != groupedKindZero route kindCol) }
    if checkGroupedSlots (withAir key wrongZero) then
      throw (IO.userError s!"Accepted wrong kind constraint at {label}")
    let some wrongAddress := wrongHeader air route
      | throw (IO.userError s!"Missing address header layout for {label}")
    if checkBlockAddresses (withAir key wrongAddress) then
      throw (IO.userError s!"Accepted wrong address role at {label}")
  IO.println "Checked all 16 grouped routes and rejected 48 altered candidate layouts"

#eval checkCandidate

#print axioms grouped_route_kinds
#print axioms grouped_address_opening
#print axioms grouped_address_role
#print axioms grouped_slot_kind
#print axioms grouped_kind

end VLean.K.Slot.Kind
