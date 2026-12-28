import Proof.K.Nested.Lift
import Proof.K.Nested.Occur.Rows

/-! Provider layouts for the remaining shift buses, from
`crates/vlean-circuit/src/rule/nested_public/shift.rs` and the candidate AIRs. -/
set_option autoImplicit false
namespace VLean.K.Nested.Close
open Swirl
open LevelNorm (Member Split on eq need natural)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

def member (bus sel : Nat) (message : List Swirl.Expr) (zeros : List Swirl.Expr := [])
    (reads : List Interaction := []) (splits : List Split := []) : Member :=
  { air := 238, selector := sel, mult := sel + 198, bus, message, zeros, reads, splits }

def dropZero := member 169 40 [c 100, k 0, c 100]
def dropStep := member 169 41 [c 100, c 118, c 121]
  [eq 41 131 (k 2), on 41 (c 141)]
  [exprRecord 41 130, need 41 4 (c 132 :: (List.range' 141 6).map c),
    need 41 165 [c 100, c 130, k 0, c 109], need 41 169 [c 109, k (-1) +ₑ c 118, c 121]]
  [natural 41 118, Occur.splitAt 41 (k (-1) +ₑ c 118) 139]

def absRow (s : Shift.Site) (zeros : List Swirl.Expr) (reads : List Interaction := [])
    (splits : List Split := []) : Member :=
  { s.member .one zeros reads (natural s.selector s.arg :: splits) with bus := 170 }

def absSame (sel : Nat) (tag : F) :=
  absRow ⟨238, sel, sel+198, 100, 109, 112, 100⟩ [Occur.kind sel 100 tag]

def absHit := absRow ⟨238, 43, 241, 100, 109, 112, 115⟩
  [eq 43 101 (k 1), eq 43 102 (c 109), on 43 (c 116), eq 43 117 (c 112)] [exprRecord 43 115]

def absKeep := absRow ⟨238, 44, 242, 100, 109, 115, 100⟩
  ([eq 44 101 (k 1), eq 44 102 (c 112)] ++
    Judgment.Normal.tagTests 44 (c 109 *ₑ k (-1) +ₑ c 112) 118 119 ++ [on 44 (c 118)])
  [] [natural 44 112]

def absSkip := absRow ⟨238, 45, 243, 100, 109, 112, 100⟩ [] []
  [Occur.splitAt 45 (c 106 *ₑ k (-1) +ₑ c 109) 115]

def absLit := absRow ⟨238, 48, 246, 100, 109, 112, 100⟩ (Occur.literal 48 100 115)

def absCompound (s : Shift.Site) (tag : F) (children : List Shift.Child) : Member :=
  let base := Lift.compound .lift ⟨s, 0⟩ tag children
  { base with bus := 170, reads := exprRecord s.selector s.source :: exprRecord s.selector s.result ::
    children.map (fun child => need s.selector 170 (Shift.childMessage s child)) }

def absApp := absCompound ⟨238, 49, 247, 118, 145, 148, 151⟩ 4
  [(127, 136, false), (100, 109, false)]
def absLam := absCompound ⟨238, 50, 248, 118, 127, 130, 133⟩ 5
  [(142, 151, false), (100, 109, true)]
def absPi := absCompound ⟨238, 51, 249, 118, 127, 130, 133⟩ 6
  [(142, 151, false), (100, 109, true)]
def absLet := absCompound ⟨238, 52, 250, 118, 127, 130, 133⟩ 7
  [(142, 151, false), (160, 169, false), (100, 109, true)]
def absProj := absCompound ⟨238, 53, 251, 100, 109, 112, 115⟩ 8 [(124, 133, false)]

def preZero := member 171 54 [k 0, c 100, c 103, c 103] [] [] [natural 54 100]
def preStep := member 171 55 [c 121, c 100, c 103, c 124] []
  [need 55 170 [c 103, k (-1) +ₑ c 121, c 100, c 112],
    need 55 171 [k (-1) +ₑ c 121, k 1 +ₑ c 100, c 112, c 124]]
  [natural 55 100, natural 55 121, Occur.splitAt 55 (k (-1) +ₑ c 121) 133]
def preRange := member 171 87 [c 112, c 100, c 103, c 115] []
  [need 87 418 [c 103, k 0, c 112, c 100, c 115]] [natural 87 100, natural 87 112]

def closeBus (lams : Bool) : Nat := if lams then 173 else 172

def closeNil (lams : Bool) : Member :=
  let (air, sel, mult, ds, j, i, body, out, lo) :=
    if lams then (238, 82, 280, 109, 119, 116, 100, 122, 131)
    else (253, 5, 188, 31, 41, 38, 22, 44, 53)
  { air, selector := sel, mult, bus := closeBus lams, message := [c ds, c j, c i, c body, c out],
    zeros := [], reads := [arrayRecord sel ds, need sel 418 [c body, c i, c j, k 0, c out]],
    splits := [natural sel i, natural sel j, Occur.splitAt sel (c (ds+4) *ₑ k (-1) +ₑ c j) lo] }

def closeCons (lams : Bool) : Member :=
  let (air, sel, tag) : Nat × Nat × F := if lams then (250, 1, 5) else (249, 2, 6)
  { air, selector := sel, mult := 72, bus := closeBus lams,
    message := [c 31, c 50, c 38, c 13, c 53],
    zeros := [eq sel 54 (k tag), eq sel 55 (c 4), eq sel 56 (c 41)],
    reads := [exprRecord sel 53, need sel 8 [c 31, c 50, c 22],
      need sel (closeBus lams) [c 31, k 1 +ₑ c 50, c 38, c 13, c 41],
      need sel 418 [c 22, c 38, c 50, k 0, c 4]],
    splits := [natural sel 38, natural sel 50] }

def mapNil := member 175 66 [c 122, c 113, c 116, c 119, c 100, c 107, c 125, c 132]
  (Occur.excludedKind 66 121 3 139 ++ Occur.excludedKind 66 121 12 141 ++ [on 66 (c 126), on 66 (c 133)])
  [arrayRecord 66 125, arrayRecord 66 132] ([113, 116, 119, 122].map (natural 66))

def snocZeros (sel start prior entry : Nat) : List Swirl.Expr :=
  [eq sel (start+1) (k 1), eq sel (start+2) (c prior), eq sel (start+3) (c entry)]

def mapCons (sel : Nat) (op : F) (x y : Nat) (extraZeros : List Swirl.Expr)
    (extraReads : List Interaction) : Member :=
  let xh := x+9
  let yh := y+9
  member 175 sel [k op, c 113, c 116, c 119, c 100, c 107, c (xh+7), c (yh+7)]
    ([on sel (c 123)] ++ snocZeros sel xh 122 x ++ snocZeros sel yh 122 y ++ extraZeros)
    ([arrayRecord sel 122, arrayRecord sel xh, arrayRecord sel yh,
      need sel 60 [c xh, c (xh+14), c (xh+7)], need sel 60 [c yh, c (yh+14), c (yh+7)],
      need sel 175 [k op, c 113, c 116, c 119, c 100, c 107, c (xh+14), c (yh+14)]] ++ extraReads)
    ([113, 116, 119].map (natural sel))

def mapInst1 := mapCons 67 1 138 168 [] [need 67 8 [c 100, k 0, c 129],
  need 67 165 [c 138, c 129, c 113, c 168]]
def mapLift := mapCons 68 2 129 159 [] [need 68 167 [c 129, c 113, c 116, c 159]]
def mapDrop := mapCons 71 4 129 159 [] [need 71 169 [c 129, c 113, c 159]]
def mapDropLift := mapCons 72 5 129 159 [] [need 72 169 [c 129, c 113, c 189],
  need 72 167 [c 189, c 116, c 119, c 159]]
def mapAbsPre := mapCons 73 6 129 159 [] [need 73 171 [c 113, c 116, c 129, c 159]]
def mapRepF := mapCons 74 7 129 159 [] [need 74 176 [c 129, c 100, c 159]]
def mapLInst := mapCons 75 8 129 159 [] [need 75 174 [c 129, c 107, c 159]]
def mapFvType := mapCons 76 9 129 159 [eq 76 130 (k 1), eq 76 132 (c 159)] [exprRecord 76 129]
def mapOther := mapCons 77 9 129 159 (Occur.excludedKind 77 129 1 189 ++ [eq 77 159 (c 129)])
  [exprRecord 77 129]
def mapInstLift := mapCons 78 10 129 159 [] [need 78 168 [c 129, c 100, c 113, c 159]]
def mapErase := mapCons 79 11 129 159 [] [need 79 177 [c 129, c 159]]

def mapGoNil (sel : Nat) (op : F) :=
  member 175 sel [k op, c 113, k 0, c 116, c 100, c 107, c 119, c 100] []
    [arrayRecord sel 119]
    [natural sel 113, natural sel 116, Occur.splitAt sel (c 116 +ₑ c 123 *ₑ k (-1)) 126]

def mapGoCons (sel : Nat) (op : F) (zeros : List Swirl.Expr) (reads : List Interaction) :=
  member 175 sel [k op, c 120, k 0, c 123, c 100, c 114, c 135, c 151]
    (snocZeros sel 107 100 142 ++ zeros)
    ([arrayRecord sel 100, arrayRecord sel 107, need sel 8 [c 135, c 123, c 126],
      need sel 175 [k op, c 120, k 0, k 1 +ₑ c 123, c 107, c 114, c 135, c 151]] ++ reads)
    [natural sel 120, natural sel 123]

def mapLiftGo := mapGoCons 70 3 [] [need 70 167 [c 126, c 120, c 104, c 142]]
def mapHoleGo := mapGoCons 81 12 [eq 81 143 (k 1), eq 81 144 (c 104 +ₑ c 120), eq 81 145 (c 126)]
  [exprRecord 81 142]

def absMembers : List Member :=
  [absSame 42 0, absHit, absKeep, absSkip, absSame 46 2, absSame 47 3, absLit,
    absApp, absLam, absPi, absLet, absProj]
def preMembers : List Member := [preZero, preStep, preRange]
def dropMembers : List Member := [dropZero, dropStep]
def closeMembers (lams : Bool) : List Member := [closeNil lams, closeCons lams]
def mapMembers : List Member :=
  [mapNil, mapInst1, mapLift, mapGoNil 69 3, mapLiftGo, mapDrop, mapDropLift, mapAbsPre,
    mapRepF, mapLInst, mapFvType, mapOther, mapInstLift, mapErase, mapGoNil 80 12, mapHoleGo]

def checkAbs (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 170 absMembers
def checkPre (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 171 preMembers
def checkDrop (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 169 dropMembers
def checkClose (key : OracleCircuit) (lams : Bool) : Bool :=
  Judgment.Normal.checkBus key (closeBus lams) (closeMembers lams)
def checkMap (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 175 mapMembers

def checkInventory (key : OracleCircuit) : Bool :=
  checkAbs key && checkPre key && checkDrop key && checkClose key false &&
    checkClose key true && checkMap key

end VLean.K.Nested.Close
