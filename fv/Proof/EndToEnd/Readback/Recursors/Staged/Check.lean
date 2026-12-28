import Proof.EndToEnd.Readback.Recursors.Staged.Inventory
import Proof.K.CandidateSlots

/-! The header of the staged seal on the candidate circuit, with mutation
controls. The other inventories in `StagedKey` have their own controls in
their folders, and here they are only matched. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Recursors
open Swirl K

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def edit (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  let airs := key.circuit.airs.mapIdx fun i a => if i = 213 then f a else a
  { key with circuit := { key.circuit with airs } }

private def isHeader (it : Interaction) : Bool := headerRow.reads.contains it

private def change (f : Interaction → Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if isHeader it then f it else it }

/-- Replace one element of the message of the header. -/
private def word (n : Nat) (e : Swirl.Expr) : Air → Air :=
  change fun it => { it with message := it.message.set n e }

private def mutations : List (String × (Air → Air)) :=
  [("no header", change fun it => { it with count := k 0 }),
    ("the header is provided", change fun it => { it with count := .neg it.count }),
    ("the header of another selector", change fun it => { it with count := c 5 }),
    ("the header on another bus", change fun it => { it with bus := 3 }),
    ("the chain starts from another state", word 0 (k 1)),
    ("another tag", word 8 (k 53)),
    ("a constant member count", word 11 (k 1)),
    ("the number of minor premises as the member count", word 11 (c 43)),
    ("the member count in another place", fun a => word 10 (c 23) (word 11 (c 57) a)),
    ("a nonzero padding word", word 12 (c 23)),
    ("the output is another state", word 16 (c 101)),
    ("no selector bit", fun a =>
      { a with zeros := a.zeros.filter fun z => !Range.requestCountBit [z] (c 4) })]

/-- The number of rejected mutations, or the label of one that is accepted or
that changes nothing. -/
def tryMutations (key : OracleCircuit) : Except String Nat := do
  let some original := key.circuit.airs[213]? | throw "missing table 213"
  for (label, f) in mutations do
    let altered := f original
    if altered.zeros == original.zeros && altered.interactions == original.interactions then
      throw s!"no change: {label}"
    if checkHeader (edit key f) then throw s!"accepted: {label}"
  return mutations.length

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (name, matched) in [
      ("header", checkHeader key),
      ("staged block", Family.Seal.checkInventory key),
      ("interfaces", Slot.FamilyIds.checkInventory key)] do
    unless matched do
      throw (IO.userError s!"K staged recursor inventory mismatch: {name}")
  match tryMutations key with
  | .error label => throw (IO.userError s!"K staged recursor mutation control failed: {label}")
  | .ok tried => IO.println s!"Matched the staged seal header in candidateCircuit and rejected {tried} mutations"

#guard Generated.candidateCircuit.any fun key =>
  checkHeader key && Family.Seal.checkInventory key && Slot.FamilyIds.checkInventory key

#guard Generated.candidateCircuit.any fun key => (tryMutations key).toOption == some 12

end VLean.EndToEnd.Recursors
