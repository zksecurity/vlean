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


def wscNode (sel : Nat) (guard : List Swirl.Expr) (children : List (Nat × Nat))
    (splits : List Split := []) :=
  member 188 sel [c 118, c 115] guard
    (exprRecord sel 118 :: children.map (fun (e, depth) => need sel 188 [c e, c depth])) splits

def wscTag (sel : Nat) (tag : F) (children : List (Nat × Nat)) :=
  wscNode sel [kind sel 118 tag] children

def wscFvar := wscNode 42 [kind 42 118 1] [(121, 120)]
  [splitAt 42 (k (-1) +ₑ c 115 +ₑ c 120 *ₑ k (-1)) 127]

def wscMembers : List Member :=
  [wscFvar, wscTag 43 4 [(120, 115), (121, 115)], wscTag 44 5 [(120, 115), (121, 115)],
    wscTag 45 6 [(120, 115), (121, 115)], wscTag 46 7 [(120, 115), (121, 115), (122, 115)],
    wscTag 47 8 [(122, 115)], wscTag 48 0 [], wscTag 49 2 [], wscTag 50 3 [],
    wscNode 51 (literal 51 118 127) []]

def wscArrayEnd := member 189 52 [c 121, c 115, c 118] []
  [arrayRecord 52 121] [splitAt 52 (c 118 +ₑ c 125 *ₑ k (-1)) 128]

def wscArrayStep := member 189 53 [c 130, c 115, c 127] []
  [need 53 8 [c 130, c 127, c 118], need 53 188 [c 118, c 115], need 53 189 [c 130, c 115, k 1 +ₑ c 127]]
  [natural 53 127]

def wscArrayMembers : List Member := [wscArrayEnd, wscArrayStep]

def checkWsc (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 188 wscMembers
def checkWscA (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 189 wscArrayMembers


def depthChild (sel field result : Nat) := need sel 187 [c field, c result]

def depthBinary (sel : Nat) (tag : F) :=
  member 187 sel [c 115, c 124]
    ([kind sel 115 tag] ++ compareZeros sel 133 ++
      [on sel (c 133 *ₑ (c 127 *ₑ k (-1) +ₑ c 130) -ₑ c 139),
       eq sel 124 (k 1 +ₑ c 127 +ₑ c 139)])
    [exprRecord sel 115, depthChild sel 117 127, depthChild sel 118 130]
    ([natural sel 127, natural sel 130] ++ compareSplits sel 133 127 130)

def depthLetLt : Swirl.Expr := k (-1) +ₑ c 127 *ₑ k (-1) +ₑ c 133 +ₑ c 142 *ₑ k (-1)
def depthLetGe : Swirl.Expr := c 127 +ₑ c 133 *ₑ k (-1) +ₑ c 142

def depthLet := member 187 39 [c 115, c 124]
  ([kind 39 115 7] ++ compareZeros 39 136 ++
    [on 39 (c 136 *ₑ (c 127 *ₑ k (-1) +ₑ c 130) -ₑ c 142)] ++ compareZeros 39 143 ++
    [on 39 (c 143 *ₑ (c 127 *ₑ k (-1) +ₑ c 133 +ₑ c 142 *ₑ k (-1)) -ₑ c 149),
      eq 39 124 (k 1 +ₑ c 127 +ₑ c 142 +ₑ c 149)])
  [exprRecord 39 115, depthChild 39 117 127, depthChild 39 118 130, depthChild 39 119 133]
  ([natural 39 127, natural 39 130, natural 39 133] ++ compareSplits 39 136 127 130 ++
    [⟨c 39 *ₑ c 144, depthLetLt, 145, 146⟩,
      ⟨c 39 *ₑ (k 1 +ₑ c 144 *ₑ k (-1)), depthLetGe, 147, 148⟩])

def depthProj := member 187 40 [c 115, c 124] [kind 40 115 8, eq 40 124 (k 1 +ₑ c 127)]
  [exprRecord 40 115, depthChild 40 119 127] [natural 40 127]

def depthLeaf := member 187 41 [c 115, k 1]
  ([(4, 124), (5, 126), (6, 128), (7, 130), (8, 132)].flatMap
    fun (tag, flag) => excludedKind 41 115 tag flag) [exprRecord 41 115]

def depthMembers : List Member :=
  [depthBinary 36 4, depthBinary 37 5, depthBinary 38 6, depthLet, depthProj, depthLeaf]

def checkDepth (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 187 depthMembers


def lbbNode (sel : Nat) (guard : List Swirl.Expr) (children : List (Nat × Swirl.Expr))
    (splits : List Split := []) :=
  member 194 sel [c 115, c 124] guard
    (exprRecord sel 115 :: children.map (fun (e, depth) => need sel 194 [c e, depth]))
    (natural sel 124 :: splits)

def lbbTag (sel : Nat) (tag : F) (children : List (Nat × Swirl.Expr)) :=
  lbbNode sel [kind sel 115 tag] children

def lbbBvar := lbbNode 71 [kind 71 115 0] [] [splitAt 71 (k (-1) +ₑ c 117 *ₑ k (-1) +ₑ c 124) 127]
def lbbBound := lbbNode 114 [] [] [splitAt 114 (c 120 *ₑ k (-1) +ₑ c 124) 127]

def lbbMembers : List Member :=
  [lbbBvar, lbbTag 72 1 [], lbbTag 73 2 [], lbbTag 74 3 [], lbbNode 75 (literal 75 115 127) [],
    lbbTag 76 4 [(117, c 124), (118, c 124)], lbbTag 77 5 [(117, c 124), (118, k 1 +ₑ c 124)],
    lbbTag 78 6 [(117, c 124), (118, k 1 +ₑ c 124)],
    lbbTag 79 7 [(117, c 124), (118, c 124), (119, k 1 +ₑ c 124)], lbbTag 80 8 [(119, c 124)],
    lbbBound]

def noFvNode (sel : Nat) (guard : List Swirl.Expr) (children : List Nat) :=
  member 195 sel [c 115] guard (exprRecord sel 115 :: children.map (fun e => need sel 195 [c e]))

def noFvTag (sel : Nat) (tag : F) (children : List Nat) :=
  noFvNode sel [kind sel 115 tag] children

def noFvBound : Member :=
  { air := 253, selector := 12, mult := 195, bus := 195, message := [c 22],
    zeros := [on 12 (c 28)], reads := [exprRecord 12 22], splits := [] }

def noFvMembers : List Member :=
  [noFvTag 81 0 [], noFvTag 82 2 [], noFvTag 83 3 [], noFvNode 84 (literal 84 115 124) [],
    noFvTag 85 4 [117, 118], noFvTag 86 5 [117, 118], noFvTag 87 6 [117, 118],
    noFvTag 88 7 [117, 118, 119], noFvTag 89 8 [119], noFvBound]

def scopeArrayEnd := member 196 90 [c 121, c 115, c 118] []
  [arrayRecord 90 121] [splitAt 90 (c 118 +ₑ c 125 *ₑ k (-1)) 128]

def scopeArrayStep := member 196 91 [c 130, c 115, c 118] [on 91 (c 126)]
  [exprRecord 91 121, need 91 8 [c 130, c 118, c 121], need 91 196 [c 130, c 115, k 1 +ₑ c 118]]
  [natural 91 118, splitAt 91 (c 115 +ₑ c 127 *ₑ k (-1)) 137]

def scopeArrayMembers : List Member := [scopeArrayEnd, scopeArrayStep]

def checkLBB (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 194 lbbMembers
def checkNoFv (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 195 noFvMembers
def checkScopeA (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 196 scopeArrayMembers


def lpNode (sel : Nat) (guard : List Swirl.Expr) (children : List (Nat × Nat)) :=
  member 190 sel [c 115, c 127, c 124] guard
    (exprRecord sel 115 :: children.map (fun (bus, e) => need sel bus [c e, c 127, c 124]))

def lpTag (sel : Nat) (tag : F) (children : List (Nat × Nat)) :=
  lpNode sel [kind sel 115 tag] children

def lpBound : Member :=
  { air := 251, selector := 4, mult := 126, bus := 190, message := [c 7, c 19, c 16],
    zeros := [on 4 (c 19)], reads := [exprRecord 4 7],
    splits := [splitAt 4 (c 14 *ₑ k (-1) +ₑ c 16) 22] }

def lpMembers : List Member :=
  [lpTag 54 0 [], lpTag 55 1 [(190, 118)], lpTag 56 2 [(191, 117)], lpTag 57 3 [(192, 118)],
    lpTag 58 4 [(190, 117), (190, 118)], lpTag 59 5 [(190, 117), (190, 118)],
    lpTag 60 6 [(190, 117), (190, 118)], lpTag 61 7 [(190, 117), (190, 118), (190, 119)],
    lpNode 62 (literal 62 115 130) [], lpTag 63 8 [(190, 119)], lpBound]

def lvNode (sel : Nat) (tag : F) (children : List Nat) (splits : List Split := []) :=
  member 191 sel [c 118, c 125, c 115] [kind sel 118 tag]
    (LevelNorm.level sel 118 :: children.map (fun l => need sel 191 [c l, c 125, c 115])) splits

def lvParam := lvNode 68 1 []
  [natural 68 125, splitAt 68 (c 120 +ₑ c 125 *ₑ k (-1)) 128,
    splitAt 68 (k (-1) +ₑ c 115 +ₑ c 120 *ₑ k (-1)) 130]

def lvMembers : List Member :=
  [lvNode 64 0 [], lvNode 65 2 [120], lvNode 66 3 [120, 121], lvNode 67 4 [120, 121], lvParam]

def lvArrayNil := member 192 69 [c 121, c 118, c 115] [on 69 (c 122)] [LevelNorm.array 69 121]

def lvArrayCons := member 192 70 [c 146, c 125, c 122]
  [on 70 (c 129), eq 70 141 (k 1), eq 70 142 (c 128), eq 70 143 (c 115)]
  [LevelNorm.array 70 128, LevelNorm.array 70 140, need 70 221 [c 140, c 134, c 146],
    need 70 191 [c 115, c 125, c 122], need 70 192 [c 134, c 125, c 122]]

def lvArrayMembers : List Member := [lvArrayNil, lvArrayCons]

def checkLpIn (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 190 lpMembers
def checkLvIn (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 191 lvMembers
def checkLvInA (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 192 lvArrayMembers

end VLean.K.Nested.Occur
