import Proof.K.Nested.Levels
import Proof.K.Nested.Apps.Rows
import Proof.K.LevelSubstitution

/-! Substitution providers from `nested_public/level.rs` and
`nested_public/shift.rs`, with the group columns of the exported K circuit. -/

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl LevelMax
open LevelNorm (on eq need array)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def levelMember (sel : Nat) (message : List Nat) (zeros : List Swirl.Expr)
    (requests : List Interaction) (splits : List Split := []) : Member :=
  ⟨241, true, sel, 286 + sel, message.map c, zeros, requests, splits⟩

private def tags (sel : Nat) (tag : F) : List Swirl.Expr :=
  [if tag == 0 then on sel (c 119) else eq sel 119 (k tag),
    if tag == 0 then on sel (c 126) else eq sel 126 (k tag)]

private def positional (sel : Nat) (zeros : List Swirl.Expr)
    (requests : List Interaction := []) (splits : List Split := []) : Member :=
  levelMember sel [118, 132, 125] zeros
    ([levelRecord (c sel) 118, levelRecord (c sel) 125, array sel 132] ++ requests) splits

def substZero := positional 13 (tags 13 0)
def substSucc := positional 14 (tags 14 2) [need 14 207 [c 120, c 132, c 127]]
def substMax := positional 15 (tags 15 3)
  [need 15 207 [c 120, c 132, c 127], need 15 207 [c 121, c 132, c 128]]
def substIMax := positional 16 (tags 16 4)
  [need 16 207 [c 120, c 132, c 127], need 16 207 [c 121, c 132, c 128]]
def substHit := positional 17 [eq 17 119 (k 1)] [need 17 9 [c 132, c 120, c 125]]
def substKeep := positional 18 (tags 18 1 ++ [eq 18 127 (c 120)]) []
  [⟨c 18, .add (c 120) (.mul (c 136) (k (-1))), 138, 139⟩]

def substMembers : List Member :=
  [substZero, substSucc, substMax, substIMax, substHit, substKeep]

def substArrayNil : Member :=
  levelMember 19 [130, 124, 118] [Levels.nilConstraint 19 130, Levels.nilConstraint 19 118]
    ([118, 124, 130].map (array 19))

def substArrayCons : Member :=
  levelMember 20 [174, 168, 138]
    ([Levels.nilConstraint 20 132] ++ Levels.snocConstraints 20 156 132 118 ++
      Levels.snocConstraints 20 162 132 125)
    ([levelRecord (c 20) 118, levelRecord (c 20) 125] ++
      [132, 138, 144, 150, 156, 162, 168, 174].map (array 20) ++
      [need 20 221 [c 156, c 144, c 174], need 20 207 [c 118, c 168, c 125],
        need 20 208 [c 144, c 168, c 150], need 20 221 [c 162, c 150, c 138]])

def substArrayMembers : List Member := [substArrayNil, substArrayCons]

private def single (sel : Nat) (zeros : List Swirl.Expr)
    (requests : List Interaction := []) : Member :=
  levelMember sel [118, 132, 135, 125] zeros
    ([levelRecord (c sel) 118, levelRecord (c sel) 125, levelRecord (c sel) 135] ++ requests)
    [⟨c sel, c 132, 133, 134⟩]

def subst1Zero := single 21 (tags 21 0)
def subst1Succ := single 22 (tags 22 2) [need 22 209 [c 120, c 132, c 135, c 127]]
def subst1Max := single 23 (tags 23 3)
  [need 23 209 [c 120, c 132, c 135, c 127], need 23 209 [c 121, c 132, c 135, c 128]]
def subst1IMax := single 24 (tags 24 4)
  [need 24 209 [c 120, c 132, c 135, c 127], need 24 209 [c 121, c 132, c 135, c 128]]
def subst1Hit : Member :=
  levelMember 25 [118, 125, 128, 128] [eq 25 119 (k 1), eq 25 120 (c 125)]
    [levelRecord (c 25) 118, levelRecord (c 25) 128] [⟨c 25, c 125, 126, 127⟩]
def subst1Keep : Member :=
  single 26 (tags 26 1 ++
    [on 26 (.sub (.mul (.add (c 120) (.mul (c 132) (k (-1)))) (c 143))
      (.add (k 1) (.mul (c 142) (k (-1))))), on 26 (c 142), eq 26 127 (c 120)])

def subst1Members : List Member :=
  [subst1Zero, subst1Succ, subst1Max, subst1IMax, subst1Hit, subst1Keep]

def checkSubst (key : OracleCircuit) : Bool := checkBus key 207 substMembers
def checkSubstArray (key : OracleCircuit) : Bool := checkBus key 208 substArrayMembers
def checkSubst1 (key : OracleCircuit) : Bool := checkBus key 209 subst1Members

end VLean.K.Nested.Substitution
