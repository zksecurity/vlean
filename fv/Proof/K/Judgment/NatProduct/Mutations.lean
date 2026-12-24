import Proof.K.Judgment.NatProduct.Inventory

/-! Controls for the inventory of the product and power helpers, on the
decoded production fixture. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatProduct
open Swirl
open LevelNorm (Member Split)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The nine providers of the four buses. -/
def members : List Member := innerMembers ++ prefixMembers ++ productMembers ++ powerMembers

/-- Controls on the same fixture. The check still passes on the key
without the LiteralValid requests of AIR 223, which the lists omit, and
with one more request under a selector on each of the four buses. It fails
once AIR 223 is moved, and once a request with an unconstrained count is
added on one of the four buses. For each of the nine members it fails once
the provider loses its multiplicity gate, is removed, has another message
or another count, or appears on AIR 222 as well, and once any one listed
polynomial, request, range check equation or range limb lookup of the
member is removed. -/
def checkMutations (key : OracleCircuit) : Bool :=
  let edit (id : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with
        airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }
  let dropZero (e : Swirl.Expr) : OracleCircuit :=
    edit air fun a => { a with zeros := a.zeros.filter (· != e) }
  let dropRead (it : Interaction) : OracleCircuit :=
    edit air fun a => { a with interactions := a.interactions.filter (· != it) }
  let dropLimb (bus limb : Nat) (gate : Swirl.Expr) : OracleCircuit :=
    edit air fun a => { a with interactions := a.interactions.filter fun it =>
      !(it.bus == bus && it.message == [c limb] && it.count == gate) }
  let alter (m : Member) (f : Interaction → Interaction) : OracleCircuit :=
    edit air fun a => { a with interactions := a.interactions.map fun it =>
      if it == m.provider then f it else it }
  let request (bus : Nat) (count : Swirl.Expr) : OracleCircuit :=
    edit air fun a => { a with interactions := a.interactions ++ [⟨bus, [], count, 1⟩] }
  checkInventory (edit air fun a =>
    { a with interactions := a.interactions.filter (·.bus != 94) }) &&
  !checkInventory (edit air fun a => { a with id := 222 }) &&
  ([97, 100, 103, 104].all fun bus =>
    checkInventory (request bus (c 0)) && !checkInventory (request bus (c 19))) &&
  members.all fun m =>
    !checkInventory (dropZero m.off) &&
    !checkInventory (dropRead m.provider) &&
    !checkInventory (alter m fun it => { it with message := it.message.dropLast }) &&
    !checkInventory (alter m fun it => { it with count := .neg (c m.selector) }) &&
    !checkInventory (edit 222 fun a => { a with interactions := a.interactions ++ [m.provider] }) &&
    (m.zeros.all fun e => !checkInventory (dropZero e)) &&
    (m.reads.all fun it => !checkInventory (dropRead it)) &&
    (m.splits.all fun s =>
      !checkInventory (dropZero (s.gate *ₑ (s.value -ₑ (c s.low +ₑ c s.high *ₑ k 65536)))) &&
      !checkInventory (dropLimb 0 s.low s.gate) && !checkInventory (dropLimb 124 s.high s.gate))

#guard Generated.candidateCircuit.any checkMutations

end VLean.K.Judgment.NatProduct
