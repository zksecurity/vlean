import Proof.K.Nested.Shift

/-! Provider layouts for the three walks in
`crates/vlean-circuit/src/rule/nested_public/shift.rs`. AIR 238 is the
residual shift group. AIRs 251–253 contain the remaining providers. -/

set_option autoImplicit false
namespace VLean.K.Nested.Lift
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (tagTests)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

inductive Walk where
  | lift
  | instLift
  | range

def Walk.bus : Walk → Nat
  | .lift => 167
  | .instLift => 168
  | .range => 418

structure Site extends Shift.Site where
  width : Nat := 0

def Walk.message (w : Walk) {α : Type} (e arg width depth out : α) : List α :=
  match w with
  | .lift | .instLift => [e, arg, depth, out]
  | .range => [e, arg, width, depth, out]

def Site.member (s : Site) (w : Walk) (zeros : List Swirl.Expr)
    (reads : List Interaction := []) (splits : List Split := []) : Member :=
  let (argReads, argSplits) := match w with
    | .lift => ([], [natural s.selector s.arg])
    | .instLift => ([arrayRecord s.selector s.arg], [])
    | .range => ([], [natural s.selector s.arg, natural s.selector s.width])
  { air := s.air, selector := s.selector, mult := s.mult, bus := w.bus,
    message := w.message (c s.source) (c s.arg) (c s.width) (c s.depth) (c s.result),
    zeros, reads := exprRecord s.selector s.source :: argReads ++ reads,
    splits := natural s.selector s.depth :: argSplits ++ splits }

def belowPoly (s : Site) (index : Nat) : Swirl.Expr :=
  k (-1) +ₑ c s.depth +ₑ c index *ₑ k (-1)

def below (w : Walk) (s : Site) (index lo : Nat) : Member :=
  s.member w [on s.selector (c (s.source+1)), eq s.selector (s.source+2) (c index)]
    [] [natural s.selector index, s.toSite.split (belowPoly s index) lo]

def same (w : Walk) (s : Site) (tag : F) : Member :=
  s.member w [eq s.selector (s.source+1) (k tag)]

def skipPoly (s : Site) : Swirl.Expr := c s.depth +ₑ c (s.source+5) *ₑ k (-1)

def skip (w : Walk) (s : Site) (lo : Nat) : Member :=
  s.member w [] [] [s.toSite.split (skipPoly s) lo]

def literal (w : Walk) (s : Site) (natBit strBit : Nat) : Member :=
  let tag := c (s.source+1)
  s.member w (tagTests s.selector (k (-9) +ₑ tag) natBit (natBit+1) ++
    tagTests s.selector (k (-10) +ₑ tag) strBit (strBit+1) ++
    [on s.selector (.sub (c natBit +ₑ c strBit) (k 1))])

def childMessage (w : Walk) (s : Site) (child : Shift.Child) : List Swirl.Expr :=
  w.message (c child.1) (c s.arg) (c s.width)
    (if child.2.2 then k 1 +ₑ c s.depth else c s.depth) (c child.2.1)

def compound (w : Walk) (s : Site) (tag : F) (children : List Shift.Child) : Member :=
  let fields := if tag == 8 then 4 else 2
  let childFields := (children.zipIdx fields).flatMap fun ((old, new, _), i) =>
    [eq s.selector (s.source+i) (c old), eq s.selector (s.result+i) (c new)]
  let projFields := if tag == 8 then
    [eq s.selector (s.result+2) (c (s.source+2)), eq s.selector (s.result+3) (c (s.source+3))]
    else []
  s.member w
    ([eq s.selector (s.source+1) (k tag), eq s.selector (s.result+1) (k tag)] ++ childFields ++ projFields)
    (exprRecord s.selector s.result :: children.flatMap (fun (old, new, _) =>
      [exprRecord s.selector old, exprRecord s.selector new]) ++
      children.map (fun child => need s.selector w.bus (childMessage w s child)))

def liftVarSite : Site := ⟨⟨238, 16, 214, 103, 115, 100, 118⟩, 0⟩

def liftVar := liftVarSite.member .lift [on 16 (c 104), eq 16 105 (c 112),
    on 16 (c 119), eq 16 120 (c 112 +ₑ c 115)]
  [exprRecord 16 118] [natural 16 112, liftVarSite.toSite.split (Shift.offset liftVarSite.toSite 112) 127]

def liftMembers : List Member :=
  [liftVar,
    below .lift ⟨⟨238, 17, 215, 103, 115, 100, 103⟩, 0⟩ 112 118,
    same .lift ⟨⟨238, 18, 216, 103, 112, 100, 103⟩, 0⟩ 1,
    skip .lift ⟨⟨238, 19, 217, 103, 112, 100, 103⟩, 0⟩ 115,
    same .lift ⟨⟨238, 20, 218, 103, 112, 100, 103⟩, 0⟩ 2,
    same .lift ⟨⟨253, 3, 186, 25, 34, 22, 25⟩, 0⟩ 3,
    literal .lift ⟨⟨238, 21, 219, 103, 112, 100, 103⟩, 0⟩ 115 117,
    compound .lift ⟨⟨238, 22, 220, 121, 148, 118, 151⟩, 0⟩ 4 [(130, 139, false), (100, 109, false)],
    compound .lift ⟨⟨238, 23, 221, 121, 130, 118, 133⟩, 0⟩ 5 [(142, 151, false), (100, 109, true)],
    compound .lift ⟨⟨238, 24, 222, 121, 130, 118, 133⟩, 0⟩ 6 [(142, 151, false), (100, 109, true)],
    compound .lift ⟨⟨238, 25, 223, 121, 130, 118, 133⟩, 0⟩ 7
      [(142, 151, false), (160, 169, false), (100, 109, true)],
    compound .lift ⟨⟨238, 26, 224, 103, 112, 100, 115⟩, 0⟩ 8 [(124, 133, false)]]

def instHitSite : Site := ⟨⟨238, 28, 226, 103, 124, 100, 115⟩, 0⟩
def instHighSite : Site := ⟨⟨238, 29, 227, 103, 124, 100, 115⟩, 0⟩

def instHit := instHitSite.member .instLift [on 28 (c 104), eq 28 105 (c 112)]
  [exprRecord 28 115, exprRecord 28 131, need 28 8 [c 124, Shift.offset instHitSite.toSite 112, c 131],
    need 28 167 [c 131, c 100, k 0, c 115]]
  [natural 28 112, instHitSite.toSite.split (Shift.offset instHitSite.toSite 112) 140,
    instHitSite.toSite.split (Shift.fromEnd instHitSite.toSite 112 128) 142]

def instHigh := instHighSite.member .instLift
  [on 29 (c 104), eq 29 105 (c 112), on 29 (c 116), eq 29 117 (c 112 +ₑ c 128 *ₑ k (-1))]
  [exprRecord 29 115]
  [natural 29 112, instHighSite.toSite.split (Shift.offset instHighSite.toSite 112) 131,
    instHighSite.toSite.split (Shift.offset instHighSite.toSite 112 +ₑ c 128 *ₑ k (-1)) 133]

def instMembers : List Member :=
  [below .instLift ⟨⟨238, 27, 225, 103, 115, 100, 103⟩, 0⟩ 112 122,
    instHit, instHigh,
    same .instLift ⟨⟨238, 30, 228, 103, 112, 100, 103⟩, 0⟩ 1,
    skip .instLift ⟨⟨238, 31, 229, 103, 112, 100, 103⟩, 0⟩ 119,
    same .instLift ⟨⟨238, 32, 230, 103, 112, 100, 103⟩, 0⟩ 2,
    same .instLift ⟨⟨238, 33, 231, 103, 112, 100, 103⟩, 0⟩ 3,
    literal .instLift ⟨⟨238, 34, 232, 103, 112, 100, 103⟩, 0⟩ 119 121,
    compound .instLift ⟨⟨238, 35, 233, 121, 157, 118, 148⟩, 0⟩ 4 [(130, 139, false), (100, 109, false)],
    compound .instLift ⟨⟨238, 36, 234, 121, 157, 118, 130⟩, 0⟩ 5 [(139, 148, false), (100, 109, true)],
    compound .instLift ⟨⟨238, 37, 235, 121, 157, 118, 130⟩, 0⟩ 6 [(139, 148, false), (100, 109, true)],
    compound .instLift ⟨⟨238, 38, 236, 121, 157, 118, 130⟩, 0⟩ 7
      [(139, 148, false), (164, 173, false), (100, 109, true)],
    compound .instLift ⟨⟨238, 39, 237, 103, 139, 100, 112⟩, 0⟩ 8 [(121, 130, false)]]

def rangeSkipSite : Site := ⟨⟨252, 3, 175, 20, 29, 17, 20⟩, 32⟩
def rangeKeepSite : Site := ⟨⟨238, 83, 281, 103, 112, 100, 103⟩, 118⟩
def rangeHitSite : Site := ⟨⟨252, 4, 176, 20, 29, 17, 38⟩, 35⟩
def rangeZeroSite : Site := ⟨⟨238, 88, 286, 103, 112, 100, 103⟩, 115⟩

def rangeSkip := rangeSkipSite.member .range [] []
  [rangeSkipSite.toSite.split (c 26 *ₑ k (-1) +ₑ c 29) 35]

def rangeKeep := rangeKeepSite.member .range [eq 83 104 (k 1), eq 83 105 (c 115)] []
  [natural 83 115, rangeKeepSite.toSite.split (c 112 *ₑ k (-1) +ₑ c 115 +ₑ c 118 *ₑ k (-1)) 121]

def rangeIndex : Swirl.Expr := k (-1) +ₑ c 17 +ₑ c 29 +ₑ c 32 *ₑ k (-1) +ₑ c 35

def rangeHit := rangeHitSite.member .range [eq 4 21 (k 1), eq 4 22 (c 32),
    on 4 (c 39), eq 4 40 rangeIndex] [exprRecord 4 38]
  [natural 4 32, rangeHitSite.toSite.split (c 29 *ₑ k (-1) +ₑ c 32) 47,
    rangeHitSite.toSite.split (k (-1) +ₑ c 29 +ₑ c 32 *ₑ k (-1) +ₑ c 35) 49]

def rangeZero := rangeZeroSite.member .range [on 88 (c 115)]

def rangeMembers : List Member :=
  [rangeSkip, rangeKeep, rangeHit,
    compound .range ⟨⟨251, 1, 123, 28, 55, 25, 61⟩, 58⟩ 4 [(37, 46, false), (7, 16, false)],
    compound .range ⟨⟨238, 84, 282, 121, 130, 118, 136⟩, 133⟩ 5 [(145, 154, false), (100, 109, true)],
    compound .range ⟨⟨253, 6, 189, 43, 52, 40, 58⟩, 55⟩ 6 [(67, 76, false), (22, 31, true)],
    compound .range ⟨⟨238, 85, 283, 121, 130, 118, 136⟩, 133⟩ 7
      [(145, 154, false), (163, 172, false), (100, 109, true)],
    compound .range ⟨⟨238, 86, 284, 103, 112, 100, 118⟩, 115⟩ 8 [(127, 136, false)],
    rangeZero]

def checkLift (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 167 liftMembers
def checkInstLift (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 168 instMembers
def checkRange (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 418 rangeMembers
def checkInventory (key : OracleCircuit) : Bool := checkLift key && checkInstLift key && checkRange key

end VLean.K.Nested.Lift
