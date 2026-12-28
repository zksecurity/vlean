import Proof.K.Family.DataRank.Inventory
import Proof.K.CandidateSlots

/-! The inventory on the candidate circuit, with mutation controls. The
list of providers makes sure that the check covers every table that
provides IndData or CtorData, and that none is counted as a request. -/

set_option autoImplicit false
namespace VLean.K.Family.DataRank
open Swirl

/-- The table, bus and multiplicity column of each provider. -/
def providers : List (Nat × Nat × Nat) :=
  [(54, 84, 78), (55, 85, 74), (212, 84, 767), (212, 85, 785),
    (213, 84, 431), (213, 84, 446), (213, 84, 462),
    (214, 85, 550), (214, 85, 559), (214, 85, 568), (242, 84, 607), (242, 85, 620)]

private def found (key : OracleCircuit) : List (Nat × Nat × Nat) :=
  key.circuit.airs.zipIdx.flatMap fun (a, n) => a.interactions.filterMap fun i =>
    match i.count with
    | .neg (.cur mult) => if dataBus i.bus then some (n, i.bus, mult) else none
    | _ => none

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (p : Interaction → Bool) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun i => if p i then f i else i }

private def drop (p : Expr → Bool) (a : Air) : Air := { a with zeros := a.zeros.filter (!p ·) }

private def register (i : Interaction) (a : Air) : Air := { a with interactions := a.interactions ++ [i] }

/-- Whether a constraint fixes this expression under the gate. -/
private def fixes (gate x : Expr) : Expr → Bool
  | .mul g (.sub y _) => g == gate && y == x
  | .mul g y => g == gate && y == x
  | _ => false

/-- The mutations of one provider and of the slot request of its row. -/
private def mutations (a : Air) (bus mult : Nat) : Except String (List (String × (Air → Air))) := do
  let provides (i : Interaction) := i.bus == bus && i.count == .neg (.cur mult)
  let [i] := a.interactions.filter provides | throw "not a single provider"
  let some id := i.message.head? | throw "no identifier"
  let some rank := i.message.getLast? | throw "no rank"
  let [j] := a.interactions.filter (slotRequest a mult id (.lit (kindOf bus)) rank)
    | throw "not a single slot request"
  let some kind := j.message[1]? | throw "no kind"
  let some slotRank := j.message[7]? | throw "no slot rank"
  return [
    ("slot request is silent", change (· == j) fun x => { x with count := .lit 0 }),
    ("slot request is a provider", change (· == j) fun x => { x with count := .neg j.count }),
    ("slot kind is free", drop (fixes j.count kind)),
    ("slot rank is free", drop (fixes j.count slotRank)),
    ("inactive rows may provide", drop fun z => inactive [z] j.count mult),
    ("another identifier", change provides fun x => { x with message := .lit 1 :: x.message.tail }),
    ("another rank", change provides fun x => { x with message := x.message.dropLast ++ [.lit 1] }),
    ("the other data bus", change provides fun x => { x with bus := 169 - bus })]

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  let mut tried := 0
  let mut all := [
    (0, "a provider without a slot request", register ⟨84, [.cur 0, .lit 0], .neg (.cur 0), 0⟩),
    (0, "a request with a free count", register ⟨85, [.cur 0, .lit 0], .cur 100000, 1⟩)]
  for (air, bus, mult) in providers do
    let some a := key.circuit.airs[air]? | throw s!"missing table {air}"
    for (label, f) in ← mutations a bus mult do
      all := (air, s!"table {air}, column {mult}: {label}", f) :: all
  for (air, label, f) in all do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if checkInventory (edit key air f) then throw s!"accepted: {label}"
    tried := tried + 1
  return tried

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless found key == providers do
    throw (IO.userError s!"K IndData and CtorData providers changed: {found key}")
  unless checkInventory key do
    throw (IO.userError "An IndData or CtorData provider has no slot request at its rank")
  match tryMutations key with
  | .error label => throw (IO.userError s!"K data rank mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched the slot requests of {providers.length} IndData and CtorData providers in \
      candidateCircuit and rejected {tried} mutations"

end VLean.K.Family.DataRank
