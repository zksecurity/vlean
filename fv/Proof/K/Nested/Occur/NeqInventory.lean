import Proof.K.Nested.Occur.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl
open LevelNorm (Member on eq need)
open Judgment.Normal (record tagTests)
open Apps (exprRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def neqPair (sel : Nat) (zeros : List Swirl.Expr) (reads : List Interaction := []) :=
  member 193 sel [c 115, c 124] zeros (exprRecord sel 115 :: exprRecord sel 124 :: reads)

def neqTag (sel : Nat) (tag : F) (zeros : List Swirl.Expr := []) (reads : List Interaction := []) :=
  neqPair sel (kind sel 115 tag :: kind sel 124 tag :: zeros) reads

def difference (x y : Nat) : Swirl.Expr := c x +ₑ c y *ₑ k (-1)

def differ (sel x y flag : Nat) : List Swirl.Expr :=
  tagTests sel (difference x y) flag (flag+1) ++ [on sel (c flag)]

def neqFields (sel : Nat) (tag : F) (x y : Nat) (zeros : List Swirl.Expr := []) :=
  neqTag sel tag (zeros ++ differ sel x y 133)

def neqChild (sel : Nat) (tag : F) (bus x y : Nat) (zeros : List Swirl.Expr := []) :=
  neqTag sel tag zeros [need sel bus [c x, c y]]

/-- The non-first digest limbs use a factored zero-test gate. Each
intermediate product is from the preceding equality flag. -/
def digestStep (sel i : Nat) : List Swirl.Expr :=
  let priorGate := 151 + 3*i
  let flag := priorGate+1
  let product := 289 + 2*i
  let diff := difference (134+i) (142+i)
  [on sel (diff *ₑ c (flag+1) -ₑ c product),
   (c sel *ₑ c priorGate) *ₑ (c product -ₑ (k 1 +ₑ c flag *ₑ k (-1))),
   on sel (c priorGate *ₑ c flag -ₑ c (priorGate+3))]

def neqDigest (sel : Nat) (tag : F) :=
  neqTag sel tag
    (tagTests sel (difference 133 141) 149 150 ++ [eq sel 149 (c 151), on sel (c 172)] ++
      (List.range 7).flatMap (digestStep sel))
    [need sel 29 (c 115 :: (List.range' 133 8).map c),
     need sel 29 (c 124 :: (List.range' 141 8).map c)]

def neqLitKind := neqPair 109 (differ 109 116 125 141)
def neqKind := neqPair 113 (differ 113 116 125 142)

def neqMembers : List Member :=
  [neqFields 92 0 117 126, neqFields 93 1 117 126,
    neqChild 94 1 193 118 127 [eq 94 117 (c 126)],
    neqChild 95 2 217 117 126,
    neqFields 96 3 117 126, neqChild 97 3 218 118 127 [eq 97 117 (c 126)],
    neqChild 98 4 193 117 126, neqChild 99 4 193 118 127 [eq 99 117 (c 126)],
    neqChild 100 5 193 117 126, neqChild 101 5 193 118 127 [eq 101 117 (c 126)],
    neqChild 102 6 193 117 126, neqChild 103 6 193 118 127 [eq 103 117 (c 126)],
    neqChild 104 7 193 117 126, neqChild 105 7 193 118 127 [eq 105 117 (c 126)],
    neqChild 106 7 193 119 128 [eq 106 117 (c 126), eq 106 118 (c 127)],
    neqDigest 107 9, neqDigest 108 10, neqLitKind,
    neqFields 110 8 117 126, neqFields 111 8 118 127 [eq 111 117 (c 126)],
    neqChild 112 8 193 119 128 [eq 112 117 (c 126), eq 112 118 (c 127)],
    neqKind]

def checkNeq (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 193 neqMembers

end VLean.K.Nested.Occur
