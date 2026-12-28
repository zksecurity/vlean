import Proof.K.Judgment.Normal.StuckRank

/-! The eight Stuck members of AIR 234, in the order of
`group-evaluation-guards` in `crates/vlean-circuit/src/groups.rs`.
The checked constraints are the ones used from `rule/guard.rs`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Stuck
open Swirl
open LevelNorm (Member Split on eq need natural)
open Normal (record tagTests childDifference)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def complement (bit : Nat) : Swirl.Expr := k 1 +ₑ c bit *ₑ k (-1)

def boolPoly (sel bit : Nat) : Swirl.Expr := on sel (c bit *ₑ (k (-1) +ₑ c bit))

def gated (sel : Nat) (gate : Swirl.Expr) (bus : Nat) (message : List Swirl.Expr) : Interaction :=
  ⟨bus, message, c sel *ₑ gate, 1⟩

def child (gate : Swirl.Expr) (parent rank : Nat) : Split :=
  ⟨gate, childDifference parent rank, rank+1, rank+2⟩

structure OptionalRed where
  input : Nat
  output : Nat
  bit : Nat
  rank : Nat
  inputFirst : Bool := false
  deriving DecidableEq

def OptionalRed.gate (s : OptionalRed) := c (s.bit+2)

def OptionalRed.difference (s : OptionalRed) :=
  if s.inputFirst then c s.input +ₑ c s.output *ₑ k (-1)
  else c s.output *ₑ k (-1) +ₑ c s.input

def OptionalRed.zeros (s : OptionalRed) (sel : Nat) : List Swirl.Expr :=
  tagTests sel s.difference s.bit (s.bit+1) ++
  [on sel (complement s.bit -ₑ s.gate)]

def OptionalRed.request (s : OptionalRed) (sel : Nat) : Interaction :=
  gated sel s.gate 20 [c s.input, c s.output, c s.rank]

def OptionalRed.split (s : OptionalRed) (sel parent : Nat) : Split :=
  child (c sel *ₑ s.gate) parent s.rank

def provider (sel subject : Nat) (neutral : F) (rank : Nat)
    (zeros : List Swirl.Expr) (reads : List Interaction) (splits : List Split := []) : Member where
  air := 234
  selector := sel
  mult := 347 + sel
  bus := 148
  message := [c subject, k neutral, c rank]
  zeros := on sel (c (subject+5)) :: zeros
  reads := record sel 3 subject 9 :: reads
  splits := natural sel rank :: splits

def fvar : Member := provider 2 30 1 39 [eq 2 22 (k 1)]
  [record 2 3 21 9, need 2 15 [c 30, c 21, c 14]]

def const : Member := provider 3 60 1 69
  ([eq 3 46 (k 3), eq 3 47 (c 21), on 3 (c 74 +ₑ c 76 -ₑ k 1)] ++
    tagTests 3 (c 22) 74 75 ++ tagTests 3 (k (-3) +ₑ c 22) 76 77)
  [record 3 3 45 9, record 3 7 21 24, need 3 15 [c 60, c 45, c 14]]

def projRed : OptionalRed := ⟨75, 57, 89, 92, false⟩
def proj : Member := provider 4 66 1 84
  ([eq 4 46 (k 8), eq 4 49 (c 75)] ++ projRed.zeros 4)
  [record 4 3 45 9, need 4 15 [c 66, c 45, c 14], projRed.request 4,
    need 4 148 [c 57, k 1, c 95]]
  [projRed.split 4 84, child (c 4) 84 95]

def recMajorRed : OptionalRed := ⟨108, 99, 206, 209, false⟩
def recTypeRed : OptionalRed := ⟨117, 52, 218, 221, false⟩
def recMany : Member := provider 5 189 1 198
  ([eq 5 78 (k 3), eq 5 79 (c 142), eq 5 143 (k 6),
    eq 5 177 (k 1), eq 5 178 (c 45), eq 5 179 (c 108),
    eq 5 69 (k 3), eq 5 70 (c 14), eq 5 15 (k 4), on 5 (c 227)] ++
    recMajorRed.zeros 5 ++ recTypeRed.zeros 5 ++ tagTests 5 (k (-1) +ₑ c 126) 227 228)
  [record 5 3 77 9, record 5 7 142 24, need 5 15 [c 189, c 77, c 38],
    need 5 127 [c 142, k 0], need 5 81 [c 142, c 139, c 90, c 203],
    record 5 5 135 7, record 5 5 86 7, record 5 5 176 7,
    need 5 60 [c 135, c 86, c 45], need 5 60 [c 176, c 169, c 38],
    recMajorRed.request 5, need 5 148 [c 99, k 1, c 212], need 5 19 [c 108, c 117, c 215],
    recTypeRed.request 5, need 5 15 [c 52, c 68, c 61], record 5 3 68 9,
    record 5 7 14 24, need 5 127 [c 14, k 0], need 5 84 [c 14, c 132, c 129, c 126, c 166, c 224]]
  [recMajorRed.split 5 198, child (c 5) 198 212, child (c 5) 198 215, recTypeRed.split 5 198,
    child (c 5) 198 203, child (c 5) 198 224]

def oneMajorRed : OptionalRed := ⟨148, 139, 261, 264, false⟩
def oneTypeRed : OptionalRed := ⟨157, 61, 273, 276, false⟩
def oneSortRed : OptionalRed := ⟨38, 212, 296, 299, true⟩
def recOne : Member := provider 6 244 1 253
  ([eq 6 87 (k 3), eq 6 88 (c 185), eq 6 186 (k 6),
    eq 6 232 (k 1), eq 6 233 (c 54), eq 6 234 (c 148),
    eq 6 78 (k 3), eq 6 79 (c 14), eq 6 15 (k 4), eq 6 166 (k 1),
    eq 6 291 (c 292), boolPoly 6 292,
    on 6 (c 289 *ₑ complement 209 -ₑ c 291),
    (c 6 *ₑ complement 292) *ₑ (c 38 -ₑ c 212),
    (c 6 *ₑ c 292) *ₑ (c 302 -ₑ k 2),
    (c 6 *ₑ c 292) *ₑ (c 303 -ₑ c 126),
    (c 6 *ₑ c 292) *ₑ c 310] ++
    oneMajorRed.zeros 6 ++ oneTypeRed.zeros 6 ++ oneSortRed.zeros 6 ++ tagTests 6 (c 172) 289 290)
  [record 6 3 86 9, record 6 7 185 24, need 6 15 [c 244, c 86, c 47],
    need 6 127 [c 185, k 0], need 6 81 [c 185, c 182, c 99, c 258],
    record 6 5 178 7, record 6 5 95 7, record 6 5 231 7,
    need 6 60 [c 178, c 95, c 54], need 6 60 [c 231, c 224, c 47],
    oneMajorRed.request 6, need 6 148 [c 139, k 1, c 267], need 6 19 [c 148, c 157, c 270],
    oneTypeRed.request 6, need 6 15 [c 61, c 77, c 70], record 6 3 77 9,
    record 6 7 14 24, need 6 127 [c 14, k 0], need 6 84 [c 14, c 175, c 172, c 166, c 209, c 279],
    need 6 86 [c 102, c 14, k 0], need 6 127 [c 102, k 0], need 6 85 [c 102, c 175, c 169, c 284],
    gated 6 (c 292) 19 [c 61, c 38, c 293], oneSortRed.request 6,
    gated 6 (c 292) 3 (c 212 :: (List.range' 302 8).map c),
    gated 6 (c 292) 4 (c 126 :: (List.range' 310 6).map c)]
  [oneMajorRed.split 6 253, child (c 6) 253 267, child (c 6) 253 270, oneTypeRed.split 6 253,
    natural 6 169, ⟨c 6, .add (k (-1)) (c 169), 287, 288⟩,
    child (c 6 *ₑ c 292) 253 293, oneSortRed.split 6 253,
    child (c 6) 253 258, child (c 6) 253 279, child (c 6) 253 284]

def opaqueMajorRed : OptionalRed := ⟨75, 47, 158, 161, false⟩
def recOpaque : Member := provider 7 141 1 150
  ([eq 7 29 (k 3), eq 7 30 (c 94), eq 7 95 (k 6),
    eq 7 129 (k 1), eq 7 130 (c 21), eq 7 131 (c 75),
    boolPoly 7 164, boolPoly 7 165,
    (c 7 *ₑ complement 164) *ₑ complement 165,
    (c 7 *ₑ c 165) *ₑ (c 172 -ₑ k 3),
    (c 7 *ₑ c 165) *ₑ (c 180 -ₑ k 2)] ++ opaqueMajorRed.zeros 7)
  [record 7 3 28 9, record 7 7 94 24, need 7 15 [c 141, c 28, c 14],
    need 7 127 [c 94, k 0], need 7 81 [c 94, c 91, c 41, c 155],
    record 7 5 87 7, record 7 5 37 7, record 7 5 128 7,
    need 7 60 [c 87, c 37, c 21], need 7 60 [c 128, c 118, c 14],
    opaqueMajorRed.request 7, gated 7 (complement 165) 148 [c 47, k 1, c 166],
    gated 7 (c 164) 83 [c 94, c 84, c 169], need 7 15 [c 47, c 63, c 56],
    gated 7 (c 165) 3 (c 63 :: (List.range' 172 8).map c),
    gated 7 (c 165) 7 (c 173 :: (List.range' 180 23).map c)]
  [opaqueMajorRed.split 7 150, child (c 7 *ₑ complement 165) 150 166,
    child (c 7) 150 155, child (c 7 *ₑ c 164) 150 169]

def quotRed : OptionalRed := ⟨63, 54, 120, 123, false⟩
def quot : Member := provider 8 102 1 111
  ([eq 8 46 (k 3), eq 8 47 (c 21), on 8 (c 116 +ₑ c 118 -ₑ k 1),
    eq 8 79 (k 4 +ₑ c 116), eq 8 90 (k 1), eq 8 91 (c 75), eq 8 92 (c 63), boolPoly 8 72] ++
    quotRed.zeros 8 ++ tagTests 8 (k (-9) +ₑ c 22) 116 117 ++ tagTests 8 (k (-10) +ₑ c 22) 118 119)
  [record 8 3 45 9, record 8 7 21 24, need 8 15 [c 102, c 45, c 14],
    record 8 5 75 7, record 8 5 89 7, need 8 60 [c 89, c 82, c 14],
    quotRed.request 8, need 8 148 [c 54, c 72, c 126]]
  [quotRed.split 8 111, child (c 8) 111 126]

def succRed : OptionalRed := ⟨59, 47, 87, 90, false⟩
def succ : Member := provider 9 68 0 77
  ([eq 9 69 (k 4), eq 9 70 (c 38), eq 9 71 (c 59), eq 9 39 (k 3), eq 9 40 (c 14),
    on 9 (c 82), boolPoly 9 56] ++ succRed.zeros 9)
  [record 9 3 38 9, need 9 6 (c 41 :: (List.range' 82 5).map c), need 9 147 [c 14, k 15, k 0],
    succRed.request 9, need 9 148 [c 47, c 56, c 93]]
  [succRed.split 9 77, child (c 9) 77 93]

def members : List Member := [fvar, const, proj, recMany, recOne, recOpaque, quot, succ]

def checkInventory (key : OracleCircuit) : Bool := Normal.checkBus key 148 members

end VLean.K.Judgment.Stuck
