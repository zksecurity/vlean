import Proof.K.AxiomSets.Expression.Layout

/-! Negative controls on the decoded candidate. Each mutation removes or
redirects one constraint or register that the AXSET bound depends on. A last
check records the one reference the bound leaves out: the set of a
projection's owner. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Expression

open Swirl Expressions

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

private def dropZero (key : OracleCircuit) (id : Nat) (e : Swirl.Expr) : OracleCircuit :=
  edit key id fun a => { a with zeros := a.zeros.filter (· != e) }

private def dropRequest (key : OracleCircuit) (id : Nat) (i : Interaction) : OracleCircuit :=
  edit key id fun a => { a with interactions := a.interactions.filter (· != i) }

private def redirect (key : OracleCircuit) (id : Nat) (old new : Interaction) : OracleCircuit :=
  edit key id fun a => { a with
    interactions := a.interactions.map fun i => if i == old then new else i }

private def binaryUnion : Interaction := union binaryGate (c 131) (c 139) (k 0)
private def letUnion : Interaction := union (c 25) (c 37) (c 45) (c 55)

/-- AIR 48: the free variable's type, the constant's slot and the binary union. -/
def binaryMutations (key : OracleCircuit) : List OracleCircuit :=
  [dropZero key 48 (c 25 *ₑ (c 42 -ₑ c 52)),
   dropZero key 48 (c 25 *ₑ (c 49 -ₑ c 59)),
   dropZero key 48 (c 62 *ₑ (c 93 -ₑ c 103)),
   dropZero key 48 (c 62 *ₑ (c 100 -ₑ c 110)),
   dropRequest key 48 (setRecord (c 25) (c 16) 40),
   -- the empty set in place of the type's set
   redirect key 48 (setRecord (c 25) (c 37) 50) (setRecord (c 25) (k 0) 50),
   -- the row's bound field in place of its own set
   redirect key 48 (setRecord (c 62) (c 16) 91) (setRecord (c 62) (c 15) 91),
   -- the slot's rank in place of its set
   redirect key 48 (setRecord (c 62) (c 68) 101) (setRecord (c 62) (c 69) 101),
   dropRequest key 48 (slotRecord (c 62) 63),
   -- a slot named by the level-array column
   redirect key 48 (slotRecord (c 62) 63) ⟨7, c 11 :: (List.range' 63 23).map c, c 62, 1⟩,
   dropRequest key 48 binaryUnion,
   -- the argument or body left out of the union
   redirect key 48 binaryUnion (union binaryGate (c 131) (k 0) (k 0)),
   -- the union requested for applications only
   redirect key 48 binaryUnion (union (c 113) (c 131) (c 139) (k 0))]

/-- AIR 49: the projection's owner and target, and the let union. -/
def ternaryMutations (key : OracleCircuit) : List OracleCircuit :=
  [dropZero key 49 ownerKind,
   dropZero key 49 (c 84 *ₑ (c 122 -ₑ c 132)),
   dropZero key 49 (c 84 *ₑ (c 129 -ₑ c 139)),
   dropRequest key 49 (setRecord (c 84) (c 16) 120),
   -- the empty set in place of the target's set
   redirect key 49 (setRecord (c 84) (c 119) 130) (setRecord (c 84) (k 0) 130),
   dropRequest key 49 (slotRecord (c 84) 85),
   dropRequest key 49 letUnion,
   -- the let body left out of the union
   redirect key 49 letUnion (union (c 25) (c 37) (c 45) (k 0))]

/-- The candidate passes and every mutation of it is rejected. -/
def checkMutations (key : OracleCircuit) : Bool :=
  checkInventory key &&
    (binaryMutations key ++ ternaryMutations key).all fun mutated => !checkInventory mutated

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkMutations

private def reads (col : Nat) : Swirl.Expr → Bool
  | .cur i | .next i => i == col
  | .add a b | .sub a b | .mul a b => reads col a || reads col b
  | .neg a => reads col a
  | _ => false

private def ownerRecord : Interaction := slotRecord (c 84) 85

/-- The AXSET field of a projection's owner, column 90 of AIR 49, occurs in
the owner's Slot record and in no constraint or other interaction. -/
def ownerSetUnused (key : OracleCircuit) : Bool :=
  key.circuit.airs.any (·.id == 49) &&
    key.circuit.airs.all fun a => a.id != 49 ||
      (a.interactions.count ownerRecord == 1 &&
        a.zeros.all (fun e => !reads 90 e) &&
        (a.interactions.filter (· != ownerRecord)).all fun it =>
          !reads 90 it.count && it.message.all fun e => !reads 90 e)

/-- The bound makes no claim about the owner's set because the candidate does
not relate it to the row. The check fails on a key that compares it with the
row's own set, in a constraint or through a store record. -/
def checkOwnerSet (key : OracleCircuit) : Bool :=
  ownerSetUnused key &&
    !ownerSetUnused (edit key 49 fun a => { a with zeros := c 84 *ₑ (c 90 -ₑ c 16) :: a.zeros }) &&
    !ownerSetUnused (edit key 49 fun a =>
      { a with interactions := setRecord (c 84) (c 90) 130 :: a.interactions })

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkOwnerSet

end VLean.K.AxiomSets.Expression
