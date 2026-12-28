import Proof.K.Family.RuleFields.Inventory
import Proof.K.CandidateSlots

/-! The inventory of the interface rules on the candidate circuit, with
mutation controls. -/

set_option autoImplicit false
namespace VLean.K.Family.RuleFields
open Swirl
open LevelNorm (Member)
open Slot.FamilyIds (places)

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (p : Interaction → Bool) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if p it then f it else it }

private def silence (p : Interaction → Bool) : Air → Air := change p fun it => { it with count := .lit 0 }

private def remove (p : Swirl.Expr → Bool) (a : Air) : Air := { a with zeros := a.zeros.filter fun z => !p z }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

/-- Every single listed part of a row, deleted from its table. -/
private def deletions (m : Member) : List (String × (Air → Air)) :=
  (m.zeros.zipIdx.map fun (z, n) => (s!"constraint {n}", remove (· == z))) ++
  (m.reads.zipIdx.map fun (it, n) => (s!"register {n}", silence (· == it))) ++
  (m.splits.zipIdx.map fun (s, n) =>
    (s!"range check {n}", silence fun x =>
      x.message.contains (.cur s.low) || x.message.contains (.cur s.high))) ++
  [("selector bit", remove fun z => Range.requestCountBit [z] (.cur m.selector))]

private def mutations : List (Nat × String × (Air → Air)) :=
  ((reader :: givers.map Giver.rule).flatMap fun m =>
    (deletions m).map fun (label, f) => (m.air, s!"row {m.air}/{m.selector}: {label}", f)) ++
  [(0, "another giver on bus 134", register ⟨134, [], .cur 0, 0⟩)] ++
  (ports.zipIdx.map fun (p, n) => (p.rule.air, s!"port {n} has another count",
    change (· == p.interaction 134) fun it => { it with count := .add it.count it.count })) ++
  (places.map fun p => (p.air, s!"place {p.air}/{p.register} reads no record",
    silence fun it => it.bus == 7 && it.count == .cur p.gate && it.message.head? == some (.cur p.slot)))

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
  unless checkInventory key do throw (IO.userError "K interface rule inventory mismatch")
  match tryMutations key with
  | .error label => throw (IO.userError s!"K interface rule mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched {givers.length + 1} interface rule rows in candidateCircuit and \
      rejected {tried} mutations"

end VLean.K.Family.RuleFields
