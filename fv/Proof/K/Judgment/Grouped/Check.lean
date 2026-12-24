import Proof.K.Judgment.Grouped
import Proof.K.Judgment.Grouped.Primitive

/-! The layout guards of the Red and DefEq members of AIR 234, of the
NatSafe providers of AIR 235 and of the Apps providers of AIR 226 on the
decoded production key, with negative controls. Every control removes or
moves one constraint, request or register that a row proof reads. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl
open LevelNorm (on eq need)
open Stuck (complement gated)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def edit (key : OracleCircuit) (id : Nat) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }

private def dropZero (key : OracleCircuit) (id : Nat) (e : Swirl.Expr) : OracleCircuit :=
  edit key id fun a => { a with zeros := a.zeros.erase e }

private def dropRead (key : OracleCircuit) (id : Nat) (it : Interaction) : OracleCircuit :=
  edit key id fun a => { a with interactions := a.interactions.erase it }

private def addRead (key : OracleCircuit) (id : Nat) (it : Interaction) : OracleCircuit :=
  edit key id fun a => { a with interactions := it :: a.interactions }

/-- Negative controls on the members of AIR 234. -/
def checkMemberMutations (key : OracleCircuit) : Bool :=
  -- red-delta-nat-left: the operator tag, the class range, the value and the Stuck premise.
  !checkInventory (dropZero key 234 (eq 0 96 (k 3))) &&
  !checkInventory (dropRead key 234 ⟨0, [c 143], c 0, 1⟩) &&
  !checkInventory (dropRead key 234 (need 0 25 [c 32, c 113, c 147])) &&
  !checkInventory (dropRead key 234 (need 0 148 [c 122, c 92, c 159])) &&
  -- red-delta-nat-right: the literal tag, the NatOp record and an optional Red request.
  !checkInventory (dropZero key 234 (eq 1 15 (k 9))) &&
  !checkInventory (dropRead key 234 (need 1 147 [c 50, c 159, c 160])) &&
  !checkInventory (dropRead key 234 (rightSecond.request 1)) &&
  -- defeq-red-ev: the step, the tail, the proof branch and the guards of the right side.
  !checkInventory (dropRead key 234 (need 10 20 [c 32, c 41, c 108])) &&
  !checkInventory (dropRead key 234 (equalRequest redTail 10 107)) &&
  !checkInventory (dropZero key 234 (eq 10 99 (c 107))) &&
  !checkInventory (dropZero key 234 ((c 10 *ₑ c 117) *ₑ (complement 113 -ₑ k 1))) &&
  !checkInventory (dropZero key 234 ((c 10 *ₑ (c 113 +ₑ c 117)) *ₑ (c 59 -ₑ c 50))) &&
  !checkInventory (dropZero key 234 (safeNeed redSafe 10 (c 183 +ₑ c 184 *ₑ k (-1)))) &&
  !checkInventory (dropRead key 234 (safeRequest redSafe 10)) &&
  !checkInventory (dropRead key 234
    (normalRequest 10 (redFinal +ₑ c 173 *ₑ k (-1)) 59 191)) &&
  !checkInventory (dropRead key 234 (gated 10 (c 117) 19 [c 50, c 14, c 197])) &&
  !checkInventory (dropZero key 234 ((c 10 *ₑ c 117) *ₑ c 217)) &&
  !checkInventory (dropZero key 234 (on 10 (c 55))) &&
  -- defeq-app-ev: the argument premise, the offset product and both needs.
  !checkInventory (dropRead key 234 (equalRequest appArguments 11 100)) &&
  !checkInventory (dropZero key 234 (product 11 (c 150) (c 188) 189)) &&
  !checkInventory (dropZero key 234 (safeNeed appSafeLeft 11 (c 196))) &&
  !checkInventory (dropZero key 234 (safeNeed appSafeRight 11 (c 197))) &&
  !checkInventory (dropRead key 234
    (gated 11 appLeft.inner.candidate 147
      [c appLeft.inner.slotB +ₑ c appLeft.inner.slotC, c appLeft.inner.cls,
        c (appLeft.inner.cls+1)])) &&
  !checkInventory (dropRead key 234 (normalRequest 11 (unclassified appRight.inner) 35 213)) &&
  -- defeq-delta-nat: both spines, the arity, the pair guards and the right side.
  !checkInventory (dropRead key 234 (need 12 61 [c 93, c 32, c 14])) &&
  !checkInventory (dropRead key 234 (need 12 61 [c 114, c 32, c 23])) &&
  !checkInventory (dropRead key 234 ⟨0, [c 146], c 12, 1⟩) &&
  !checkInventory (dropZero key 234 ((c 12 *ₑ c 148) *ₑ c 216)) &&
  !checkInventory (dropZero key 234 ((c 12 *ₑ c 148) *ₑ c 128)) &&
  !checkInventory (dropZero key 234 (safeNeed openSafe 12 (c 218))) &&
  !checkInventory (dropRead key 234 (openFull.request 12)) &&
  -- A provider register moved off its bus and a multiplicity gate removed.
  !checkInventory (edit key 234 fun a => { a with
    interactions := a.interactions.map fun it =>
      if it == appEv.provider then { it with bus := 0 } else it }) &&
  !checkInventory (dropZero key 234 deltaOpen.off)

/-- Negative controls on the NatSafe and Apps providers. -/
def checkBusMutations (key : OracleCircuit) : Bool :=
  !checkNatSafe (dropRead key 235 (need 0 20 [c 2, c 11, c 25])) &&
  !checkNatSafe (dropRead key 235 (need 1 148 [c 2, k 0, c 34])) &&
  !checkNatSafe (dropZero key 235 (on 1 (c 25))) &&
  !checkNatSafe (addRead key 234 safeRed.provider) &&
  !checkApps (dropZero key 226 (on 2 (c 15))) &&
  !checkApps (dropZero key 226 (eq 3 24 (k 4))) &&
  !checkApps (dropZero key 226 (eq 3 50 (c 32))) &&
  !checkApps (dropRead key 226 (need 3 61 [c 5, c 32, c 14])) &&
  !checkApps (addRead key 234 appsNil.provider)

#guard Generated.candidateCircuit.any checkInventory
#guard Generated.candidateCircuit.any checkNatSafe
#guard Generated.candidateCircuit.any checkApps

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkMemberMutations

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkBusMutations

#print axioms deltaNatLeft_row
#print axioms deltaNatRight_row
#print axioms redEv_row
#print axioms appEv_row
#print axioms deltaOpen_row
#print axioms safe_step
#print axioms readsApps
#print axioms readsPrimitive
#print axioms guards_below
#print axioms red
#print axioms defeq

end VLean.K.Judgment.Grouped
