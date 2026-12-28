import Proof.K.LevelMax.Records
import Proof.K.LevelNorm.Inventory

/-! Layout of the first nested-public level rules in AIR 241
(`group-np-level`). The member order is from `groups.rs` and the level
schema fragment. The constraints and interactions are from
`crates/vlean-circuit/src/rule/nested_public/level.rs`, with columns
checked against the exported K circuit. -/

set_option autoImplicit false
namespace VLean.K.Nested.Levels
open Swirl LevelMax
open LevelNorm (on eq need array)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def member (sel : Nat) (message : List Nat) (zeros : List Swirl.Expr)
    (requests : List Interaction) : Member :=
  ⟨241, true, sel, 286 + sel, message.map c, zeros, requests, []⟩

/-- Cleared `Spec::is_zero` indicator at column 132 for the difference
between two fields, with the inverse witness at column 133. -/
def differ (sel a b : Nat) : List Swirl.Expr :=
  let difference := .add (c a) (.mul (c b) (k (-1)))
  [on sel (.sub (.mul difference (c 133)) (.add (k 1) (.mul (c 132) (k (-1))))),
    on sel (c 132)]

private def neqMember (sel : Nat) (zeros : List Swirl.Expr)
    (requests : List Interaction := []) : Member :=
  member sel [118, 125] zeros
    ([levelRecord (c sel) 118, levelRecord (c sel) 125] ++ requests)

def neqKind : Member := neqMember 0 (differ 0 119 126)

def neqParam : Member :=
  neqMember 1 ([eq 1 119 (k 1), eq 1 126 (k 1)] ++ differ 1 120 127)

private def neqChild (sel : Nat) (tag : F) (isRight : Bool) : Member :=
  neqMember sel
    ([eq sel 119 (k tag), eq sel 126 (k tag)] ++
      (if isRight then [eq sel 120 (c 127)] else []))
    [need sel 217 (if isRight then [c 121, c 128] else [c 120, c 127])]

def neqSucc : Member := neqChild 2 2 false
def neqMaxLeft : Member := neqChild 3 3 false
def neqMaxRight : Member := neqChild 4 3 true
def neqIMaxLeft : Member := neqChild 5 4 false
def neqIMaxRight : Member := neqChild 6 4 true

def clNeqMembers : List Member :=
  [neqKind, neqParam, neqSucc, neqMaxLeft, neqMaxRight, neqIMaxLeft, neqIMaxRight]

/-- Every interaction on ClNeq is a bit-count request or one of its seven
providers, and each provider has the required constraints and reads. -/
def checkClNeq (key : OracleCircuit) : Bool := checkBus key 217 clNeqMembers

/-- The selected row reads an empty level-array record at `start`. -/
def nilConstraint (sel start : Nat) : Swirl.Expr := on sel (c (start + 1))

/-- The selected row reads a snoc record at `start` with the given prefix
and entry columns. -/
def snocConstraints (sel start prior entry : Nat) : List Swirl.Expr :=
  [eq sel (start + 1) (k 1), eq sel (start + 2) (c prior), eq sel (start + 3) (c entry)]

def concatNil : Member :=
  member 11 [118, 124, 118] [nilConstraint 11 124] [array 11 118, array 11 124]

def concatSnoc : Member :=
  member 12 [118, 124, 130]
    (snocConstraints 12 124 136 148 ++ snocConstraints 12 130 142 148)
    ([118, 124, 130, 136, 142].map (array 12) ++
      [levelRecord (c 12) 148, need 12 221 [c 118, c 136, c 142]])

def lConcatMembers : List Member := [concatNil, concatSnoc]

def checkLConcat (key : OracleCircuit) : Bool := checkBus key 221 lConcatMembers

def neqNilCons : Member :=
  member 7 [118, 124] [nilConstraint 7 118, eq 7 125 (k 1)] [array 7 118, array 7 124]

def neqConsNil : Member :=
  member 8 [118, 124] [eq 8 119 (k 1), nilConstraint 8 124] [array 8 118, array 8 124]

def neqHead : Member :=
  member 9 [162, 168]
    ([nilConstraint 9 132] ++ snocConstraints 9 150 132 118 ++ snocConstraints 9 156 132 125)
    ([levelRecord (c 9) 118, levelRecord (c 9) 125] ++
      [132, 138, 144, 150, 156, 162, 168].map (array 9) ++
      [need 9 221 [c 150, c 138, c 162], need 9 221 [c 156, c 144, c 168],
        need 9 217 [c 118, c 125]])

def neqTail : Member :=
  member 10 [149, 155] ([nilConstraint 10 125] ++ snocConstraints 10 143 125 118)
    ([levelRecord (c 10) 118] ++ [125, 131, 137, 143, 149, 155].map (array 10) ++
      [need 10 221 [c 143, c 131, c 149], need 10 221 [c 143, c 137, c 155],
        need 10 218 [c 131, c 137]])

def npLvNeqAMembers : List Member := [neqNilCons, neqConsNil, neqHead, neqTail]

def checkNpLvNeqA (key : OracleCircuit) : Bool := checkBus key 218 npLvNeqAMembers

end VLean.K.Nested.Levels
