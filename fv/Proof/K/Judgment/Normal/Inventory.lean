import Proof.K.LevelNorm.Inventory
import Proof.K.CandidateSlots

/-! The Normal providers of AIR 237, in the order of `group-normal`
in `crates/vlean-circuit/src/groups.rs`. The polynomials and requests
come from `Rule::normal` in `crates/vlean-circuit/src/rule/guard.rs`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Normal
open Swirl
open LevelNorm (Member Split on eq need natural)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def record (selector bus start width : Nat) : Interaction :=
  need selector bus ((List.range' start width).map c)

def modePoly (selector stage : Nat) : Swirl.Expr :=
  on selector ((k (-1) +ₑ c stage) *ₑ (k (-2) +ₑ c stage))

def previous (parent : Nat) : Swirl.Expr := k (-1) +ₑ c parent

def childDifference (parent child : Nat) : Swirl.Expr := previous parent +ₑ c child *ₑ k (-1)

def tagTests (selector : Nat) (value : Swirl.Expr) (bit inverse : Nat) : List Swirl.Expr :=
  [on selector (value *ₑ c bit), on selector (value *ₑ c inverse -ₑ (k 1 +ₑ c bit *ₑ k (-1)))]

def shape : Member where
  air := 237
  selector := 0
  mult := 124
  bus := 155
  message := [c 5, c 14, c 17]
  zeros := [modePoly 0 14]
  reads := [need 0 154 [c 5]]
  splits := [natural 0 17]

def stuck : Member where
  air := 237
  selector := 1
  mult := 125
  bus := 155
  message := [c 5, c 14, c 20]
  zeros := [modePoly 1 14, on 1 (c 17 *ₑ (k (-1) +ₑ c 17))]
  reads := [need 1 148 [c 5, c 17, c 25]]
  splits := [natural 1 20, ⟨c 1, childDifference 20 25, 26, 27⟩]

def partialRec : Member where
  air := 237
  selector := 2
  mult := 126
  bus := 155
  message := [c 36, c 54, c 69]
  zeros := [modePoly 2 54, eq 2 46 (k 3), eq 2 47 (c 12), eq 2 48 (c 63), eq 2 13 (k 6)]
  reads := [record 2 5 5 7, record 2 7 12 24, record 2 3 45 9, need 2 15 [c 36, c 45, c 5],
    need 2 127 [c 12, k 0], need 2 81 [c 12, c 60, c 57, c 74]]
  splits := [natural 2 57, natural 2 60, natural 2 69, ⟨c 2, childDifference 69 74, 75, 76⟩,
    ⟨c 2, c 9 *ₑ k (-1) +ₑ c 57 +ₑ c 60, 77, 78⟩]

def partialQuot : Member where
  air := 237
  selector := 3
  mult := 127
  bus := 155
  message := [c 36, c 54, c 63]
  zeros := [modePoly 3 54, eq 3 46 (k 3), eq 3 47 (c 12), eq 3 48 (c 57),
    on 3 (c 68 +ₑ c 70 -ₑ k 1)] ++
    tagTests 3 (k (-9) +ₑ c 13) 68 69 ++ tagTests 3 (k (-10) +ₑ c 13) 70 71
  reads := [record 3 5 5 7, record 3 7 12 24, record 3 3 45 9, need 3 15 [c 36, c 45, c 5]]
  splits := [natural 3 63, ⟨c 3, k 4 +ₑ c 9 *ₑ k (-1) +ₑ c 68, 72, 73⟩]

def proj : Member where
  air := 237
  selector := 4
  mult := 128
  bus := 155
  message := [c 12, c 33, c 85]
  zeros := [eq 4 33 (k 1), eq 4 22 (k 8), eq 4 23 (c 36), eq 4 24 (c 30),
    eq 4 25 (c 60), on 4 (c 93), on 4 (c 123),
    eq 4 95 (c 97), on 4 (c 97 *ₑ c 121 -ₑ c 123),
    (c 4 *ₑ c 97) *ₑ c 129,
    (c 4 *ₑ c 97) *ₑ (c 130 -ₑ (k 1 +ₑ c 121 *ₑ k (-1))),
    on 4 ((k (-5) +ₑ c 98) *ₑ c 121 -ₑ c 129),
    on 4 ((k (-5) +ₑ c 98) *ₑ c 122 -ₑ c 130)] ++
    tagTests 4 (k (-10) +ₑ c 77) 93 94 ++ tagTests 4 (k (-3) +ₑ c 77) 95 96
  reads := [record 4 3 21 9, record 4 3 76 9, need 4 15 [c 12, c 21, c 5],
    need 4 155 [c 60, k 1, c 90], need 4 15 [c 60, c 76, c 69],
    ⟨7, c 78 :: (List.range' 98 23).map c, c 4 *ₑ c 97, 1⟩]
  splits := [natural 4 85, ⟨c 4, childDifference 85 90, 91, 92⟩]

def members : List Member := [shape, stuck, partialRec, partialQuot, proj]

/-- Classify all interactions on a bus, including requests by unrelated AIRs. -/
def checkBus (key : OracleCircuit) (bus : Nat) (rules : List Member) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun it =>
    it.bus != bus || (if it.weight == 1 then Range.requestCountBit a.zeros it.count
      else rules.any fun m => a.id == m.air && it == m.provider)) &&
  rules.all fun m => (key.circuit.airs[m.air]?).any m.matches

def checkInventory (key : OracleCircuit) : Bool := checkBus key 155 members

#guard Generated.candidateCircuit.any checkInventory

end VLean.K.Judgment.Normal
