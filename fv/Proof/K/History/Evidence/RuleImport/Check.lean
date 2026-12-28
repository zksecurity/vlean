import Proof.K.History.Evidence.RuleImport.Rows
import Proof.K.CandidateSlots

/-! The inventory of the rule rows on the candidate circuit, with mutation
controls. The key has one table for each AIR of the inventory, so that the check
does not hold because a table is absent. -/

set_option autoImplicit false
namespace VLean.K.History.RuleImport
open Swirl
open RecItem (localPlans)

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

private def drop (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.filter (· != it) }

private def mutations : List (Nat × String × (Air → Air)) :=
  (localPlans.flatMap fun p =>
    [("constructor", p.ctorRequest), ("recursor", p.recRequest), ("earlier state", p.request),
      ("right side", GroupedExport.hashRequest p.gate p.rhs p.hash),
      ("rule digest", GroupedExport.compressStep p.gate p.second p.hash p.digest),
      ("next state", GroupedExport.compressStep p.gate p.prior p.digest p.next)].map
        fun (label, it) => (p.air, s!"row {p.air}/{p.gate} without its {label}", drop it)) ++
  [(213, "first direct row without its array", drop (GroupedExport.snocRequest 5 13 16)),
    (213, "first direct row with a nonempty array",
      fun a => { a with zeros := a.zeros.filter (· != .mul (.cur 5) (.cur 16)) })]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for id in [212, 213, 214, 242] do
    unless (key.circuit.airs.filter (·.id == id)).length == 1 do
      throw (IO.userError s!"K rule transport has no single table {id}")
  unless checkInventory key do throw (IO.userError "K rule transport inventory mismatch")
  for (id, label, f) in mutations do
    if checkInventory (edit key id f) then
      throw (IO.userError s!"K rule transport accepted: {label}")
  IO.println s!"Matched {localPlans.length} rule rows and the first direct row in candidateCircuit and \
    rejected {mutations.length} mutations"

end VLean.K.History.RuleImport
