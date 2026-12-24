import Proof.K.NatOp.Inventory

/-! The reserved-name branch of AIR 11, from `slot_air` in
`crates/vlean-circuit/src/store.rs`. There are 36 pins, in the order of
`vlean_hash::reserved::reserved_names`. The setup export interleaves the
name and address roots, starting at root 32, with 16 signed slots per root.

The first-limb indicators and inverses occupy columns 84–155. Column 156
starts the gated comparison of the full name, with an indicator, inverse
and next gate for each of the eight limbs. Column 180 gates the eight
address equalities and clears the private flag in column 38. -/

set_option autoImplicit false
namespace VLean.K.Slot.Reserved

open Swirl
local notation "c" => Swirl.Expr.cur
local notation "p" => Swirl.Expr.param
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def pinCount : Nat := 36

def nameRoot (i : Nat) : Nat := 32 + 2 * i
def addressRoot (i : Nat) : Nat := nameRoot i + 1

def nameSlot (i : Nat) : Nat := 16 * nameRoot i
def addressSlot (i : Nat) : Nat := 16 * addressRoot i

def pick (i : Nat) : Nat := 84 + 2 * i
def gate (l : Nat) : Nat := 156 + 3 * l

def firstLimb (i : Nat) : Swirl.Expr := p (nameSlot i + 1) +ₑ c 14

def picks : Swirl.Expr :=
  NatOp.sum (c (pick 0)) ((List.range (pinCount - 1)).map fun i => c (pick (i + 1)))

def candidateGate : Swirl.Expr := c 0 *ₑ picks -ₑ c (gate 0)

def nameGap (l : Nat) : Swirl.Expr :=
  NatOp.sum (c (14 + l))
    ((List.range pinCount).map fun i => c (pick i) *ₑ p (nameSlot i + 1 + 2 * l))

def addressTerm (l i : Nat) : Swirl.Expr := c (pick i) *ₑ p (addressSlot i + 2 * l)

def candidateAddress (l : Nat) : Swirl.Expr :=
  NatOp.sum (addressTerm l 0) ((List.range (pinCount - 1)).map fun i => addressTerm l (i + 1))

def advance (l : Nat) : Swirl.Expr := c (gate l) *ₑ c (gate l + 1) -ₑ c (gate (l + 1))

def nameTest (l : Nat) : List Swirl.Expr :=
  Shape.isZero (gate l) (nameGap l) (gate l + 1) (gate l + 2) ++ [advance l]

def addressEq (l : Nat) : Swirl.Expr := c (gate 8) *ₑ (c (22 + l) -ₑ candidateAddress l)

def publicEq : Swirl.Expr := c (gate 8) *ₑ c 38

def zeros : List Swirl.Expr :=
  (List.range pinCount).flatMap (fun i => Shape.isZero 0 (firstLimb i) (pick i) (pick i + 1)) ++
  [candidateGate] ++ (List.range 8).flatMap nameTest ++
  (List.range 8).map addressEq ++ [publicEq]

/-- Require the reserved-name constraints at AIR 11. The batch's store
inventory separately checks the bus 7 provider and request counts. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs[11]?).any fun a => a.id == 11 && zeros.all a.zeros.contains

theorem zeros_of_inventory {key : OracleCircuit} {a : Air}
    (checked : checkInventory key = true) (airAt : key.circuit.airs[11]? = some a) :
    ∀ e ∈ zeros, e ∈ a.zeros := by
  simp only [checkInventory, airAt, Option.any_some, Bool.and_eq_true] at checked
  exact fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp checked.2 e he)

#guard Generated.candidateCircuit.any checkInventory

private def modifySlot (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.modify 11 f } }

private def replaceParam (old new : Nat) : Swirl.Expr → Swirl.Expr
  | .param i => .param (if i == old then new else i)
  | .add a b => .add (replaceParam old new a) (replaceParam old new b)
  | .sub a b => .sub (replaceParam old new a) (replaceParam old new b)
  | .mul a b => .mul (replaceParam old new a) (replaceParam old new b)
  | .neg a => .neg (replaceParam old new a)
  | e => e

/-- Deleting any required polynomial, redirecting a name or address
parameter, or changing the slot AIR identifier fails the inventory. -/
def checkMutations (key : OracleCircuit) : Bool :=
  (zeros.all fun e => !checkInventory (modifySlot key fun a =>
    { a with zeros := a.zeros.filter (· != e) })) &&
  !checkInventory (modifySlot key fun a =>
    { a with zeros := a.zeros.map (replaceParam (nameSlot 0 + 1) (nameSlot 0)) }) &&
  !checkInventory (modifySlot key fun a =>
    { a with zeros := a.zeros.map (replaceParam (addressSlot 35 + 14) (addressSlot 34 + 14)) }) &&
  !checkInventory (modifySlot key fun a => { a with id := 12 })

#guard Generated.candidateCircuit.any checkMutations

end VLean.K.Slot.Reserved
