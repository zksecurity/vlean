import Proof.K.Family.DataFields.Inventory
import Proof.K.CandidateSlots

/-! The inventory on the candidate circuit, with mutation controls. The list
of providers makes sure that the inventory covers every table that provides
IndData or CtorData, and that none is counted as a request. -/

set_option autoImplicit false
namespace VLean.K.Family.DataFields
open Swirl

/-- The providers in the key, by table, bus and multiplicity column. -/
private def found (key : OracleCircuit) : List (Nat × Nat × Nat) :=
  key.circuit.airs.flatMap fun a => a.interactions.filterMap fun it =>
    match it.count with
    | .neg (.cur mult) => if DataRank.dataBus it.bus then some (a.id, it.bus, mult) else none
    | _ => none

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (p : Interaction → Bool) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if p it then f it else it }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

private def Source.mutations (s : Source) : List (Nat × String × (Air → Air)) :=
  let label (text : String) := s!"table {s.air}, column {s.mult}: {text}"
  let altered (text : String) (f : List Swirl.Expr → List Swirl.Expr) := (s.air, label text,
    change (· == s.interaction) fun it => { it with message := f it.message })
  ((List.range s.values.length).map fun n =>
    altered s!"value {n} is free" fun m => m.set (n + 1) (.cur 100000)) ++
  [altered "another slot" fun m => m.set 0 (.cur 100000),
    altered "another rank" fun m => m.set (s.values.length + 1) (.cur 100000),
    (s.air, label "the other data bus",
      change (· == s.interaction) fun it => { it with bus := 169 - it.bus }),
    (s.air, label "inactive rows may provide",
      fun a => { a with zeros := a.zeros.filter fun z => !DataRank.inactive [z] (.cur s.gate) s.mult })]

/-- The registers of an import row that tie its slot and its entry. -/
private def importMutations (route : ExportCore.Route) : List (Nat × String × (Air → Air)) :=
  [(route.air, s!"import {route.air} without its CORE",
      change (· == Slot.importRequest route) fun it => { it with count := .lit 0 }),
    (route.air, s!"import {route.air} without the address of its slot",
      fun a => change (Slot.tiesSlot a route) (fun it => { it with count := .lit 0 }) a)] ++
  route.compressions.map fun reg => (route.air, s!"import {route.air} without compression {reg.1}",
    fun a => { a with interactions := a.interactions.set reg.1 { reg.2 with count := .lit 0 } })

private def mutations : List (Nat × String × (Air → Air)) :=
  [(0, "an unlisted provider", register ⟨84, [.cur 0, .lit 0], .neg (.cur 0), 0⟩),
    (0, "a request with a free count", register ⟨85, [.cur 0, .lit 0], .cur 100000, 1⟩)] ++
  sources.flatMap Source.mutations ++
  (Slot.importRoutes.filter fun route => imports.any (·.air == route.air)).flatMap importMutations

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (air, label, f) in mutations do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if checkInventory (edit key air f) then throw s!"accepted: {label}"
  return mutations.length

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless found key == sources.map fun s => (s.air, s.bus, s.mult) do
    throw (IO.userError s!"K IndData and CtorData providers changed: {found key}")
  unless checkInventory key do
    throw (IO.userError "An IndData or CtorData provider does not match its interface header")
  match tryMutations key with
  | .error label => throw (IO.userError s!"K data field mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched the fields of {sources.length} IndData and CtorData providers in \
      candidateCircuit and rejected {tried} mutations"

end VLean.K.Family.DataFields
