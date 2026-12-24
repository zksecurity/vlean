import Proof.K.Nested.Shift.Rows

/-! Provider layouts from `rule/nested_public/occur.rs` and the selector
allocation in `groups.rs`. The checks use the generated circuit's actual
messages, constraints, and store reads. -/

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (tagTests)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def member (bus sel : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr := []) (reads : List Interaction := [])
    (splits : List Split := []) : Member :=
  { air := 240, selector := sel, mult := sel + 173, bus, message, zeros, reads, splits }

def splitAt (sel : Nat) (value : Swirl.Expr) (lo : Nat) : Split :=
  ⟨c sel, value, lo, lo + 1⟩

def kind (sel start : Nat) (tag : F) : Swirl.Expr :=
  if tag = 0 then on sel (c (start+1)) else eq sel (start+1) (k tag)

def literal (sel start natBit : Nat) : List Swirl.Expr :=
  tagTests sel (k (-9) +ₑ c (start+1)) natBit (natBit+1) ++
  tagTests sel (k (-10) +ₑ c (start+1)) (natBit+2) (natBit+3) ++
  [on sel (c natBit +ₑ c (natBit+2) -ₑ k 1)]

def or2 (sel a b product out : Nat) : List Swirl.Expr :=
  [on sel (c a *ₑ c b -ₑ c product),
   on sel (c a +ₑ c b +ₑ c product *ₑ k (-1) -ₑ c out)]

def or3 (sel a b d product product' out : Nat) : List Swirl.Expr :=
  [on sel (c a *ₑ c b -ₑ c product),
   on sel ((c a +ₑ c b +ₑ c product *ₑ k (-1)) *ₑ c d -ₑ c product'),
   on sel (c a +ₑ c b +ₑ c d +ₑ c product *ₑ k (-1) +ₑ c product' *ₑ k (-1) -ₑ c out)]

def boccSkip := member 186 25 [c 115, c 124, k 0] [] [exprRecord 25 115]
  [splitAt 25 (c 120 *ₑ k (-1) +ₑ c 124) 127]

def boccBvar := member 186 26 [c 118, c 127, c 115]
  ([kind 26 118 0] ++ tagTests 26 (c 120 *ₑ k (-1) +ₑ c 127) 132 133 ++ [on 26 (c 132 -ₑ c 115)])
  [exprRecord 26 118]

def boccLeaf (sel : Nat) (guard : List Swirl.Expr) :=
  member 186 sel [c 115, c 124, k 0] guard [exprRecord sel 115]

def boccChild (sel field : Nat) (i : Swirl.Expr) (bit : Nat) : Interaction :=
  need sel 186 [c field, i, c bit]

def boccBinary (sel : Nat) (tag : F) (body : Swirl.Expr) :=
  member 186 sel [c 124, c 133, c 121] (kind sel 124 tag :: or2 sel 115 118 138 121)
    [exprRecord sel 124, boccChild sel 126 (c 133) 115, boccChild sel 127 body 118]
    [natural sel 133]

def boccLet := member 186 34 [c 127, c 136, c 124] (kind 34 127 7 :: or3 34 115 118 121 141 142 124)
  [exprRecord 34 127, boccChild 34 129 (c 136) 115, boccChild 34 130 (c 136) 118,
    boccChild 34 131 (k 1 +ₑ c 136) 121] [natural 34 136]

def boccProj := member 186 35 [c 121, c 130, c 118]
  [kind 35 121 8, eq 35 115 (c 118)]
  [exprRecord 35 121, boccChild 35 125 (c 130) 115]

def boccMembers : List Member :=
  [boccSkip, boccBvar,
    boccLeaf 27 [kind 27 115 1], boccLeaf 28 [kind 28 115 2], boccLeaf 29 [kind 29 115 3],
    boccLeaf 30 (literal 30 115 127),
    boccBinary 31 4 (c 133), boccBinary 32 5 (k 1 +ₑ c 133), boccBinary 33 6 (k 1 +ₑ c 133),
    boccLet, boccProj]

def checkBOcc (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 186 boccMembers

end VLean.K.Nested.Occur
