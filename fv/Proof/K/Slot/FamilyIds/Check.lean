import Proof.K.Slot.FamilyIds
import Proof.K.CandidateSlots

/-! The inventory of the member interfaces on the candidate circuit, with
mutation controls. The match needs every constraint, request and range check
that the inventory lists, and it allows no other provider on the buses. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl
open LevelNorm (Member)

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

/-- The checks of this folder alone. The seal inventory has its own controls. -/
private def own (key : OracleCircuit) : Bool :=
  checkInventory key && checkHeads key && checkPrivate key

private def change (p : Interaction → Bool) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if p it then f it else it }

private def silence (p : Interaction → Bool) : Air → Air := change p fun it => { it with count := .lit 0 }

private def remove (p : Swirl.Expr → Bool) (a : Air) : Air := { a with zeros := a.zeros.filter fun z => !p z }

private def register (it : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [it] }

/-- The rows of the inventory. -/
def rows : List Member := [root, step, rules] ++ kinds.map Kind.rule ++ places.map Place.rule

/-- Every single listed part of a row, deleted from its table. -/
private def deletions (m : Member) : List (String × (Air → Air)) :=
  (m.zeros.zipIdx.map fun (z, n) => (s!"constraint {n}", remove (· == z))) ++
  (m.reads.zipIdx.map fun (it, n) => (s!"request {n}", silence (· == it))) ++
  (m.splits.zipIdx.map fun (s, n) =>
    (s!"range check {n}", silence fun x =>
      x.message.contains (.cur s.low) || x.message.contains (.cur s.high))) ++
  [("selector bit", remove fun z => Range.requestCountBit [z] (.cur m.selector))]

private def mutations : List (Nat × String × (Air → Air)) :=
  (rows.flatMap fun m => (deletions m).map fun (label, f) => (m.air, s!"row {m.air}/{m.selector}: {label}", f)) ++
  (buses.flatMap fun (bus, ports) => (0, s!"another provider on bus {bus}", register ⟨bus, [], .cur 0, 0⟩) ::
    ports.zipIdx.map fun (p, n) => (p.rule.air, s!"bus {bus}: port {n} has another count",
      change (· == p.interaction bus) fun it => { it with count := .add it.count it.count })) ++
  [(0, "another provider on bus 132", register ⟨132, [], .neg (.cur 0), 0⟩)] ++
  (places.map fun p => (p.air, s!"coordinates {p.register} on another row",
    change (· == ⟨132, p.coordinates, .neg (.cur p.lookups), 0⟩) fun it => { it with message := it.message.drop 1 })) ++
  (heads.map fun (air, gate, slot, _) => (air, s!"head {air}/{gate}/{slot} reads no name",
    silence fun it => it.bus == 7 && it.count == .cur gate && it.message.head? == some (.cur slot))) ++
  (heads.map fun (air, gate, slot, name) => (air, s!"head {air}/{gate}/{slot} absorbs another name",
    change (fun it => it.bus == 7 && it.count == .cur gate && it.message.head? == some (.cur slot))
      fun it => { it with message := it.message.map fun e => if e == .cur name then .cur (name + 1) else e })) ++
  [(11, "the public flag is not a bit",
      remove fun z => z == .mul (.cur 38) (.add (.lit (-1)) (.cur 38))),
    (11, "a private slot has no rank bound", silence fun it => it.message.contains (.cur 40))]

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (air, label, f) in mutations do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if own (edit key air f) then throw s!"accepted: {label}"
  return mutations.length

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (name, matched) in [
      ("interfaces", checkInventory key),
      ("exported names", checkHeads key),
      ("private slots", checkPrivate key),
      ("seals", Family.Seal.checkInventory key),
      ("public names", PublicNames.checkInventory key)] do
    unless matched do
      throw (IO.userError s!"K member interface inventory mismatch: {name}")
  match tryMutations key with
  | .error label => throw (IO.userError s!"K member interface mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched {rows.length} member interface rows in candidateCircuit and \
      rejected {tried} mutations"

end VLean.K.Slot.FamilyIds
