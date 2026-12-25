import Proof.K.Family.Parent.BlockDigest
import Proof.K.Family.Parent.Inventory
import Proof.K.Nested.Publication
import Proof.K.CandidateSlots

/-! The inventories of the parent search on the candidate circuit, with mutation
controls. Each control changes one listed part of one row and the inventory of
that row must reject the changed key. These are the three checks of
`ParentChecks`. The publication inventory has its own controls in
`Nested/Publication/Check.lean`. -/

set_option autoImplicit false
namespace VLean.K.Family.Parent
open Swirl
open LevelNorm (Member)

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def silence (it : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun x => if x == it then { x with count := .lit 0 } else x }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

private def deletions (m : Member) : List (String × (Air → Air)) :=
  (m.zeros.zipIdx.map fun (z, n) =>
    (s!"constraint {n}", fun a : Air => { a with zeros := a.zeros.filter (· != z) })) ++
  m.reads.zipIdx.map fun (it, n) => (s!"request {n}", silence it)

/-- A second provider with another payload. -/
private def rogue (m : Member) : Interaction := { m.provider with message := m.message.reverse }

private def mutations (providers others : List Member) : List (Nat × String × (Air → Air)) :=
  (providers ++ others).flatMap (fun m => (deletions m).map fun (label, f) =>
    (m.air, s!"AIR {m.air}, selector {m.selector}: {label}", f)) ++
  providers.map fun m => (m.air, s!"AIR {m.air}: second provider on bus {m.bus}", register (rogue m))

def tryMutations (key : OracleCircuit) (check : OracleCircuit → Bool) (providers others : List Member) :
    Except String Nat := do
  let listed := mutations providers others
  for (air, label, f) in listed do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if check (edit key air f) then throw s!"accepted: {label}"
  return listed.length

private def checkOne (key : OracleCircuit) (name : String) (check : OracleCircuit → Bool)
    (providers others : List Member) : IO Unit := do
  unless check key do throw (IO.userError s!"K {name} inventory mismatch")
  match tryMutations key check providers others with
  | .error label => throw (IO.userError s!"K {name} mutation control failed: {label}")
  | .ok tried => IO.println s!"Matched the {name} rows in candidateCircuit and rejected {tried} mutations"

def checkConcrete (key : OracleCircuit) : IO Unit := do
  checkOne key "parent" checkInventory (interfaceRoot :: stagedParent :: directParents) rows
  checkOne key "block digest" BlockDigest.checkInventory
    ([BlockDigest.indexNil, BlockDigest.indexSnoc] ++ BlockDigest.hashes) []
  unless Nested.Publication.checkInventory key do throw (IO.userError "K nested publication inventory mismatch")
  IO.println "Matched the nested publication rows in candidateCircuit"

end VLean.K.Family.Parent

/-- Run with `lake env lean --run Proof/K/Family/Parent/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw (IO.userError "K candidate circuit did not pass checked decoding")
  VLean.K.Family.Parent.checkConcrete key
