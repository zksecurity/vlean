import Proof.K.Family.MemberType
import Proof.K.Family.Common.Check
import Proof.K.CandidateSlots

/-! The type requests of the interface rows on the candidate circuit, with mutation
controls. The other checks of `History.Batch.member_type` have their own controls.
This file only confirms that they hold on the same circuit. -/

set_option autoImplicit false
namespace VLean.K.Family.MemberType
open Swirl
open Slot.FamilyIds (Kind kinds)

private def edit (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a => if i = air then f a else a } }

private def change (x : Kind) (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if it == typeRead x then f it else it }

/-- The message with another expression at one position. -/
private def put (n : Nat) (e : Swirl.Expr) (it : Interaction) : Interaction :=
  { it with message := it.message.set n e }

/-- Changes of the type request of one row, and of the selector that gates it. -/
private def mutationsOf (x : Kind) : List (String × (Air → Air)) :=
  [("no type request", change x fun it => { it with count := .lit 0 }),
    ("the request counts twice", change x fun it => { it with count := .add it.count it.count }),
    ("the request is a provider", change x fun it => { it with count := .neg it.count }),
    ("the request has a free count", change x fun it => { it with count := .cur 1 }),
    ("the request is on the bus of closed digests", change x fun it => { it with bus := 29 }),
    ("the request has another rank", change x (put 0 (.add (.lit 1) (.cur 1)))),
    ("the request has the rank of the record", change x (put 0 (.cur 9))),
    ("the request has the value of the slot", change x (put 1 (.cur 6))),
    ("the request has a free term", change x (put 1 (.lit 0))),
    ("the selector is not a bit", fun a =>
      { a with zeros := a.zeros.filter fun z => !Range.requestCountBit [z] (.cur 0) })] ++
  (List.range 8).map fun i =>
    (s!"word {i} of the digest is free", change x (put (2 + i) (.lit 0)))

private def mutations : List (Nat × String × (Air → Air)) :=
  kinds.flatMap fun x => (mutationsOf x).map fun (label, f) => (x.air, s!"AIR {x.air}: {label}", f)

/-- The number of rejected mutations, or the label of one that is accepted. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  for (air, label, f) in mutations do
    let some original := key.circuit.airs[air]? | throw s!"missing table {air}"
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if checkInventory (edit key air f) then throw s!"accepted: {label}"
  return mutations.length

/-- The interface rows have no other register on bus 136. The proof does not need
this. -/
def checkComplete (key : OracleCircuit) : Bool :=
  kinds.all fun x => (key.circuit.airs[x.air]?).any fun a =>
    (a.interactions.filter (·.bus == 136)) == [typeRead x]

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (name, matched) in [
      ("type requests", checkInventory key),
      ("single type request", checkComplete key),
      ("block roots", Common.checkAll key),
      ("exported names", Slot.FamilyIds.checkHeads key),
      ("private slots", Slot.FamilyIds.checkPrivate key),
      ("import arities", Slot.checkImportArities key)] do
    unless matched do throw (IO.userError s!"K member type inventory mismatch: {name}")
  match tryMutations key with
  | .error label => throw (IO.userError s!"K member type mutation control failed: {label}")
  | .ok tried =>
    IO.println s!"Matched {kinds.length} member type requests in candidateCircuit and \
      rejected {tried} mutations"

end VLean.K.Family.MemberType
