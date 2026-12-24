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


def excludedKind (sel start : Nat) (tag : F) (flag : Nat) : List Swirl.Expr :=
  tagTests sel (k (-tag) +ₑ c (start+1)) flag (flag+1) ++ [on sel (c flag)]

/-- The selected difference is ranged on both sides of the comparison. -/
def compareZeros (sel flag : Nat) : List Swirl.Expr :=
  [on sel (c flag *ₑ (k (-1) +ₑ c flag)), on sel (c flag -ₑ c (flag+1))]

def compareSplits (sel flag left right : Nat) : List Split :=
  [⟨c sel *ₑ c (flag+1), k (-1) +ₑ c left *ₑ k (-1) +ₑ c right, flag+2, flag+3⟩,
   ⟨c sel *ₑ (k 1 +ₑ c (flag+1) *ₑ k (-1)), c left +ₑ c right *ₑ k (-1), flag+4, flag+5⟩]

def occMessage (e names lo hi : Nat) (b : Swirl.Expr) : List Swirl.Expr :=
  [c e, c names, c lo, c hi, b]

def occChild (sel e names lo hi b : Nat) := need sel 181 (occMessage e names lo hi (c b))

def occLeaf (sel : Nat) (guard : List Swirl.Expr) :=
  member 181 sel (occMessage 115 130 127 124 (k 0)) guard [exprRecord sel 115]

def occFvar := member 181 3 (occMessage 118 133 130 127 (c 115))
  ([kind 3 118 1] ++ compareZeros 3 140 ++ compareZeros 3 146 ++
    [on 3 ((k 1 +ₑ c 140 *ₑ k (-1)) *ₑ c 146 -ₑ c 152), on 3 (c 152 -ₑ c 115)])
  [exprRecord 3 118]
  ([natural 3 130, natural 3 127] ++ compareSplits 3 140 120 130 ++ compareSplits 3 146 120 127)

def occConst := member 181 4 (occMessage 118 133 130 127 (c 115)) [kind 4 118 3]
  [exprRecord 4 118, need 4 46 [c 120, c 133, c 115]]

def occBinary (sel : Nat) (tag : F) :=
  member 181 sel (occMessage 124 139 136 133 (c 121)) (kind sel 124 tag :: or2 sel 115 118 146 121)
    [exprRecord sel 124, occChild sel 126 139 136 133 115, occChild sel 127 139 136 133 118]

def occLet := member 181 8 (occMessage 127 142 139 136 (c 124)) (kind 8 127 7 :: or3 8 115 118 121 149 150 124)
  [exprRecord 8 127, occChild 8 129 142 139 136 115, occChild 8 130 142 139 136 118,
    occChild 8 131 142 139 136 121]

def occProj := member 181 9 (occMessage 121 136 133 130 (c 118))
  [kind 9 121 8, eq 9 115 (c 118)] [exprRecord 9 121, occChild 9 125 136 133 130 115]

def occMembers : List Member :=
  [occLeaf 0 [kind 0 115 0], occLeaf 1 [kind 1 115 2], occLeaf 2 (literal 2 115 137), occFvar,
    occConst, occBinary 5 4, occBinary 6 5, occBinary 7 6, occLet, occProj]

def occAnyEnd := member 182 10 [c 131, c 124, c 121, c 115, c 118, k 0] []
  [arrayRecord 10 131] [splitAt 10 (c 118 +ₑ c 135 *ₑ k (-1)) 138]

def occAnyStep := member 182 11 [c 149, c 142, c 139, c 133, c 136, c 121] (or2 11 115 118 156 121)
  [need 11 8 [c 149, c 136, c 124], occChild 11 124 142 139 133 115,
    need 11 182 [c 149, c 142, c 139, c 133, k 1 +ₑ c 136, c 118]]
  [natural 11 136]

def occAnyMembers : List Member := [occAnyEnd, occAnyStep]

def mentConst := member 183 12 [c 118, c 127, c 115] [kind 12 118 3]
  [exprRecord 12 118, need 12 46 [c 120, c 127, c 115]]

def mentFvar := member 183 13 [c 118, c 127, c 115] [kind 13 118 1]
  [exprRecord 13 118, need 13 183 [c 121, c 127, c 115]]

def mentBinary (sel : Nat) (tag : F) :=
  member 183 sel [c 124, c 133, c 121] (kind sel 124 tag :: or2 sel 115 118 140 121)
    [exprRecord sel 124, need sel 183 [c 126, c 133, c 115], need sel 183 [c 127, c 133, c 118]]

def mentLet := member 183 17 [c 127, c 136, c 124] (kind 17 127 7 :: or3 17 115 118 121 143 144 124)
  [exprRecord 17 127, need 17 183 [c 129, c 136, c 115], need 17 183 [c 130, c 136, c 118],
    need 17 183 [c 131, c 136, c 121]]

def mentProj := member 183 18 [c 124, c 133, c 121] (kind 18 124 8 :: or2 18 115 118 140 121)
  [exprRecord 18 124, need 18 46 [c 126, c 133, c 115], need 18 183 [c 128, c 133, c 118]]

def mentLeaf := member 183 19 [c 115, c 124, k 0]
  ([(3, 131), (1, 133), (4, 135), (5, 137), (6, 139), (7, 141), (8, 143)].flatMap
    fun (tag, flag) => excludedKind 19 115 tag flag) [exprRecord 19 115]

def mentMembers : List Member :=
  [mentConst, mentFvar, mentBinary 14 4, mentBinary 15 5, mentBinary 16 6, mentLet, mentProj, mentLeaf]

def piDomMentPi := member 184 20 [c 124, c 133, c 121] (kind 20 124 6 :: or2 20 115 118 140 121)
  [exprRecord 20 124, need 20 183 [c 126, c 133, c 115], need 20 184 [c 127, c 133, c 118]]

def piDomMentOther := member 184 21 [c 115, c 124, k 0] (excludedKind 21 115 6 131) [exprRecord 21 115]

def piDomMentMembers : List Member := [piDomMentPi, piDomMentOther]

def piDomsOccZero := member 185 22 [c 115, c 130, c 127, c 124, k 0, k 0]

def piDomsOccPi := member 185 23 [c 124, c 142, c 136, c 133, c 139, c 121]
  (kind 23 124 6 :: or2 23 115 118 151 121)
  [exprRecord 23 124, occChild 23 126 142 136 133 115,
    need 23 185 [c 127, c 142, c 136, c 133, k (-1) +ₑ c 139, c 118]]
  [splitAt 23 (k (-1) +ₑ c 139) 149]

def piDomsOccShort := member 185 24 [c 115, c 133, c 127, c 124, c 130, k 0]
  (excludedKind 24 115 6 142) [exprRecord 24 115]

def piDomsOccMembers : List Member := [piDomsOccZero, piDomsOccPi, piDomsOccShort]

def checkOcc (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 181 occMembers
def checkOccAny (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 182 occAnyMembers
def checkMent (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 183 mentMembers
def checkPiDomMent (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 184 piDomMentMembers
def checkPiDomsOcc (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 185 piDomsOccMembers


end VLean.K.Nested.Occur
