import Proof.K.Judgment.Grouped
import Proof.K.Judgment.Grouped.Primitive

/-! The layout guards of the Red and DefEq members of AIR 234, of the
NatSafe providers of AIR 235, of the Apps providers of AIR 226 and of the
EtaFields, EtaMajor and EtaData providers of AIRs 195, 196, 198 and 199 on
the decoded production key, with negative controls. Every control removes, moves or
adds one constraint, request or register that a row proof reads. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl
open LevelNorm (on eq need)
open Stuck (complement gated boolPoly)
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

/-- Negative controls on `red-iota-eta`, member 13 of AIR 234. -/
def checkIotaMutations (key : OracleCircuit) : Bool :=
  -- The recursor application: the head, the slot kind, the level count and the major premise.
  !checkInventory (dropZero key 234 (eq 13 122 (k 3))) &&
  !checkInventory (dropZero key 234 (eq 13 202 (k 6))) &&
  !checkInventory (dropZero key 234 (eq 13 270 (c 203))) &&
  !checkInventory (dropZero key 234 (eq 13 262 (c 164))) &&
  !checkInventory (dropRead key 234 (need 13 81 [c 201, c 189, c 134, c 277])) &&
  -- The reduction of the major premise, its expansion and its neutrality.
  !checkInventory (dropRead key 234 (etaMajorRed.request 13)) &&
  !checkInventory (dropRead key 234 (need 13 90 [c 72, c 173, c 286])) &&
  !checkInventory (dropRead key 234 (need 13 148 [c 72, k 1, c 289])) &&
  -- The constructor: its kind, its data and the privacy of the rule.
  !checkInventory (dropZero key 234 (eq 13 141 (k 5))) &&
  !checkInventory (dropRead key 234 (need 13 85 [c 140, c 51, c 118, c 292])) &&
  !checkInventory (dropRead key 234 (need 13 128 [c 234, k 0])) &&
  -- The recursor type: its rank, its descent and its binders.
  !checkInventory (dropRead key 234 (need 13 24 [c 201, c 203, c 204, c 295])) &&
  !checkInventory (dropZero key 234 (eq 13 295 (c 277))) &&
  !checkInventory (dropRead key 234 ⟨0, [c 296], c 13, 1⟩) &&
  !checkInventory (dropRead key 234 (need 13 105 [c 204, c 263, c 225])) &&
  -- The firing premise: the flag, both gates, both requests and the descent of the certificate.
  !checkInventory (dropRead key 234 (need 13 86 [c 140, c 81, c 182])) &&
  !checkInventory (dropZero key 234 (boolPoly 13 28)) &&
  !checkInventory (dropZero key 234 (on 13 (complement 28 -ₑ c 298))) &&
  !checkInventory (dropZero key 234 (eq 13 28 (c 299))) &&
  !checkInventory (dropRead key 234 (gated 13 (c 298) 157 [c 81, c 300])) &&
  !checkInventory (dropRead key 234 (gated 13 (c 299) 160
    [c 201, c 266, c 21, c 140, c 81, c 41, c 47, c 31, c 130, c 292, c 300])) &&
  !checkInventory (dropRead key 234 ⟨0, [c 303], c 13 *ₑ c 299, 1⟩) &&
  -- The rule: closed, within the universe arity, authenticated, instantiated and applied.
  !checkInventory (dropZero key 234 (on 13 (c 239))) &&
  !checkInventory (dropRead key 234 ⟨0, [c 313], c 13, 1⟩) &&
  !checkInventory (dropRead key 234 itemAddress) &&
  !checkInventory (dropRead key 234 (need 13 82 (c 201 :: c 137 :: digestCols 339))) &&
  !checkInventory (dropRead key 234 (need 13 109 [c 234, c 266, c 243])) &&
  !checkInventory (dropRead key 234 (need 13 61 [c 105, c 252, c 63])) &&
  !checkInventory (dropZero key 234 (on 13 (c 68))) &&
  -- The provider register moved off its bus and its multiplicity gate removed.
  !checkInventory (edit key 234 fun a => { a with
    interactions := a.interactions.map fun it =>
      if it == iotaEta.provider then { it with bus := 0 } else it }) &&
  !checkInventory (dropZero key 234 iotaEta.off)

/-- Negative controls on the EtaMajor and EtaData providers and on the
rank guards of buses 89, 90 and 91. -/
def checkEtaMutations (key : OracleCircuit) : Bool :=
  -- eta-major: the constructor, the family, the arity and the four premises.
  !checkEtaMajor (dropZero key 198 (c 0 *ₑ (c 85 -ₑ k 3))) &&
  !checkEtaMajor (dropZero key 198 (c 0 *ₑ (c 71 -ₑ c 124))) &&
  !checkEtaMajor (dropZero key 198 (c 0 *ₑ (c 128 -ₑ c 37))) &&
  !checkEtaMajor (dropRead key 198 ⟨86, [c 93, c 35, k 0], c 0, 1⟩) &&
  !checkEtaMajor (dropRead key 198 ⟨84, [c 35, c 121, k 0, k 1, k 0, c 135], c 0, 1⟩) &&
  !checkEtaMajor (dropRead key 198 ⟨15, [c 59, c 68, c 117], c 0, 1⟩) &&
  !checkEtaMajor (dropRead key 198 ⟨19, [c 10, c 1, c 141], c 0, 1⟩) &&
  !checkEtaMajor (dropRead key 198 ⟨20, [c 1, c 59, c 147], c 146, 1⟩) &&
  !checkEtaMajor (dropRead key 198 ⟨89, [c 35, c 10, c 77, k 1, c 150], c 0, 1⟩) &&
  !checkEtaMajor (dropRead key 198 ⟨91, [c 59, c 153], c 0, 1⟩) &&
  !checkEtaMajor (dropRead key 198 ⟨0, [c 151], c 0, 1⟩) &&
  -- eta-data: the sort, its level, the zero flag and the type premise.
  !checkEtaData (dropZero key 199 (c 0 *ₑ (c 27 -ₑ k 2))) &&
  !checkEtaData (dropZero key 199 (c 0 *ₑ (c 28 -ₑ c 19))) &&
  !checkEtaData (dropZero key 199 (c 0 *ₑ c 24)) &&
  !checkEtaData (dropRead key 199 ⟨19, [c 10, c 1, c 40], c 0, 1⟩) &&
  -- A second provider on either bus, and providers without a checked rank.
  !checkEtaMajor (addRead key 234 ⟨90, [c 72, c 173, c 286], .neg (c 363), 0⟩) &&
  !checkEtaData (addRead key 198 ⟨91, [c 59, c 153], .neg (c 156), 0⟩) &&
  !checkEtaRanks (addRead key 234 ⟨90, [c 72, c 173, c 286], .neg (c 363), 0⟩) &&
  !checkEtaRanks (addRead key 234 ⟨89, [c 81, c 72, c 114, k 1, c 286], .neg (c 363), 0⟩) &&
  !checkEtaRanks (dropRead key 198 ⟨0, [c 131], c 0, 1⟩) &&
  !checkEtaRanks (dropZero key 199 (c 0 *ₑ (c 35 -ₑ (c 36 +ₑ c 37 *ₑ k 65536))))

/-- Negative controls on the EtaFields providers of AIRs 195 and 196. -/
def checkFieldsMutations (key : OracleCircuit) : Bool :=
  -- fields-nil: the array tag.
  !checkEtaFields (dropZero key 195 (c 0 *ₑ c 38)) &&
  -- fields-snoc: the array, the projection, the exact flag and both premises.
  !checkEtaFields (dropZero key 196 (c 0 *ₑ (c 38 -ₑ k 1))) &&
  !checkEtaFields (dropZero key 196 (c 0 *ₑ (c 40 -ₑ c 60))) &&
  !checkEtaFields (dropZero key 196 (c 0 *ₑ (c 52 -ₑ k 8))) &&
  !checkEtaFields (dropZero key 196 (c 0 *ₑ (c 54 -ₑ c 48))) &&
  !checkEtaFields (dropZero key 196 (c 0 *ₑ c 34 -ₑ c 77)) &&
  !checkEtaFields (dropZero key 196 (c 77 *ₑ (c 51 -ₑ c 60))) &&
  !checkEtaFields (dropRead key 196 ⟨89, [c 10, c 1, c 44, c 34, c 74], c 0, 1⟩) &&
  !checkEtaFields (dropRead key 196 ⟨0, [c 75], c 0, 1⟩) &&
  !checkEtaFields (dropRead key 196 ⟨21, [c 51, c 60, k 1, c 81], c 80, 1⟩) &&
  -- A third provider on the bus.
  !checkEtaFields (addRead key 198 ⟨89, [c 35, c 10, c 77, k 1, c 150], .neg (c 156), 0⟩)

#guard Generated.candidateCircuit.any checkInventory
#guard Generated.candidateCircuit.any checkNatSafe
#guard Generated.candidateCircuit.any checkApps
#guard Generated.candidateCircuit.any checkEtaMajor
#guard Generated.candidateCircuit.any checkEtaData
#guard Generated.candidateCircuit.any checkEtaFields
#guard Generated.candidateCircuit.any checkEtaRanks
#guard Generated.candidateCircuit.any Projection.checkTail

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkMemberMutations

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkBusMutations

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkIotaMutations

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkEtaMutations

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkFieldsMutations

#print axioms deltaNatLeft_row
#print axioms deltaNatRight_row
#print axioms redEv_row
#print axioms appEv_row
#print axioms deltaOpen_row
#print axioms iotaEta_row
#print axioms safe_step
#print axioms readsApps
#print axioms readsPrimitive
#print axioms readsEtaFields
#print axioms readsEtaData
#print axioms readsEtaMajor
#print axioms guards_below
#print axioms red_delta_nat
#print axioms red_iota_eta
#print axioms red
#print axioms defeq

end VLean.K.Judgment.Grouped
