import Proof.K.Nested.Substitution.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl
open LevelNorm (Member Split on eq need array level)
open Judgment.Normal (record tagTests)
open Apps (exprRecord)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def exprMember (sel src us dst : Nat) (zeros : List Swirl.Expr)
    (reads : List Interaction) (splits : List Split := [])
    (air : Nat := 238) (mult : Nat := 198 + sel) : Member :=
  { air, selector := sel, mult, bus := 174, message := [c src, c us, c dst],
    zeros, reads, splits }

def exprSkip : Member :=
  exprMember 56 100 109 100 [] [exprRecord 56 100, array 56 109]
    [⟨c 56, .mul (c 107) (k (-1)), 115, 116⟩]

def exprBvar : Member :=
  exprMember 57 100 109 100 [on 57 (c 101)] [exprRecord 57 100, array 57 109]

def exprFvar : Member :=
  exprMember 58 100 136 109
    [eq 58 101 (k 1), eq 58 103 (c 118), eq 58 110 (k 1),
      eq 58 111 (c 102), eq 58 112 (c 127)]
    ([100, 109, 118, 127].map (exprRecord 58) ++
      [array 58 136, need 58 174 [c 118, c 136, c 127]])

def exprSort : Member :=
  exprMember 59 100 132 109
    [eq 59 101 (k 2), eq 59 102 (c 118), eq 59 110 (k 2), eq 59 111 (c 125)]
    [exprRecord 59 100, exprRecord 59 109, level 59 118, level 59 125,
      array 59 132, need 59 207 [c 118, c 132, c 125]]

def exprConst : Member :=
  exprMember 60 100 130 121
    [eq 60 101 (k 3), eq 60 103 (c 109), eq 60 122 (k 3),
      eq 60 123 (c 102), eq 60 124 (c 115)]
    [exprRecord 60 100, exprRecord 60 121, array 60 109, array 60 115,
      array 60 130, need 60 208 [c 109, c 130, c 115]]

def exprLit : Member :=
  exprMember 61 100 109 100
    (tagTests 61 (.add (k (-9)) (c 101)) 115 116 ++
      tagTests 61 (.add (k (-10)) (c 101)) 117 118 ++
      [on 61 (.sub (.add (c 115) (c 117)) (k 1))])
    [exprRecord 61 100, array 61 109]

def exprBinary (sel src us dst left left' right right' : Nat) (tag : F)
    (air : Nat := 238) (mult : Nat := 198 + sel) : Member :=
  exprMember sel src us dst
    [eq sel (src+1) (k tag), eq sel (dst+1) (k tag),
      eq sel (src+2) (c left), eq sel (src+3) (c right),
      eq sel (dst+2) (c left'), eq sel (dst+3) (c right')]
    ([src, dst, left, left', right, right'].map (exprRecord sel) ++
      [array sel us, need sel 174 [c left, c us, c left'], need sel 174 [c right, c us, c right']])
    [] air mult

def exprApp := exprBinary 62 118 154 145 127 136 100 109 4
def exprLam := exprBinary 63 118 154 127 136 145 100 109 5
def exprPi := exprBinary 4 40 76 49 58 67 22 31 6 253 187

def exprLet : Member :=
  exprMember 64 118 154 127
    [eq 64 119 (k 7), eq 64 128 (k 7), eq 64 120 (c 136), eq 64 121 (c 160),
      eq 64 122 (c 100), eq 64 129 (c 145), eq 64 130 (c 169), eq 64 131 (c 109)]
    ([100, 109, 118, 127, 136, 145, 160, 169].map (exprRecord 64) ++
      [array 64 154, need 64 174 [c 136, c 154, c 145], need 64 174 [c 160, c 154, c 169],
        need 64 174 [c 100, c 154, c 109]])

def exprProj : Member :=
  exprMember 65 100 136 109
    [eq 65 101 (k 8), eq 65 110 (k 8), eq 65 104 (c 118),
      eq 65 111 (c 102), eq 65 112 (c 103), eq 65 113 (c 127)]
    ([100, 109, 118, 127].map (exprRecord 65) ++
      [array 65 136, need 65 174 [c 118, c 136, c 127]])

def exprMembers : List Member :=
  [exprSkip, exprBvar, exprFvar, exprSort, exprConst, exprLit,
    exprApp, exprLam, exprPi, exprLet, exprProj]

def checkExpr (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 174 exprMembers

end VLean.K.Nested.Substitution
