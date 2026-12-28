import Proof.K.Judgment.LiteralTyping.Masked.Rows
import Proof.K.CandidateSlots

/-! Controls for the empty axiom set checks of the literal typing rows, run
on the exported production circuit. The checks need every AXSET request and
every digest limb of each member. The layout in `LiteralTyping.Rows` accepts
the same mutations, so it does not imply these checks. -/

set_option autoImplicit false
namespace VLean.K.Judgment.LiteralTyping
open Swirl
local notation "c" => Swirl.Expr.cur

/-- The four literal typing AIRs with their shapes. -/
def literalRows : List (Nat × Shape) :=
  [(134, stringShape), (135, natShape), (144, stringShape), (145, natShape)]

/-- Mutations of the empty set check of one member. They send the AXSET
request on another bus, for another column or with a zero count, or they
remove a limb equation. The registers keep their positions, which the base
layout fixes for the providers. A limb equation can also use the negative
parameter slot or the digest of the singleton set at parameter 368. -/
def Member.mutations (m : Member) : List (Air → Air) :=
  let request (f : Interaction → Interaction) (a : Air) : Air :=
    { a with interactions := a.interactions.map fun i =>
        if i == m.axiomRead then f i else i }
  let equation (i : Nat) (f : Swirl.Expr → Option Swirl.Expr) (a : Air) : Air :=
    { a with zeros := a.zeros.filterMap fun e =>
        if some e == m.emptySet[i]? then f e else some e }
  let limb (i start : Nat) : Swirl.Expr :=
    .mul (c 0) (.sub (c (m.rank - 8 + i)) (.param (start + 2 * i)))
  [request fun i => { i with bus := 35 },
    request fun i => { i with message := c (m.slot + 5) :: i.message.tail },
    request fun i => { i with count := .lit 0 }] ++
  (List.range 8).flatMap fun i =>
    [equation i fun _ => none, equation i fun _ => some (limb i 353),
      equation i fun _ => some (limb i 368)]

private def mutate (key : OracleCircuit) (air : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.mapIdx fun i a => if i == air then f a else a } }

private def mutants (key : OracleCircuit) : List OracleCircuit :=
  literalRows.flatMap fun (air, s) =>
    s.members.flatMap fun m => m.mutations.map (mutate key air)

/-- The production circuit passes. Every mutation of a member fails the empty
set checks alone. They also fail once a string AIR replaces a natural one or
the converse. -/
def checkMaskedControls (key : OracleCircuit) : Bool :=
  let replaced := [(134, 135), (135, 134), (144, 145), (145, 144)].map fun (i, j) =>
    mutate key i fun a => key.circuit.airs[j]?.getD a
  checkInventory key && checkEmptySets key &&
  (mutants key).all (fun bad => checkInventory bad && !checkEmptySets bad) &&
  replaced.all fun bad => !checkEmptySets bad

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any fun key =>
  (mutants key).length == 540 && checkMaskedControls key && Slot.checkTypes key &&
    Constants.checkDeclarationRanks key

end VLean.K.Judgment.LiteralTyping
