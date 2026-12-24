import Proof.K.Nested.Apps

/-! Provider layouts for NpInst1 and NpInstL. The sites are from
`rule/nested_public/shift.rs`, the alphabetical schema field order in
`rule.rs`, and the selector order in `groups.rs`. AIR 238 is the residual
shift group. AIRs 249–253 hold the frequent rules. -/

set_option autoImplicit false
namespace VLean.K.Nested.Shift
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (tagTests)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

inductive Walk where
  | one
  | list

def Walk.bus : Walk → Nat
  | .one => 165
  | .list => 166

structure Site where
  air : Nat
  selector : Nat
  mult : Nat
  source : Nat
  arg : Nat
  depth : Nat
  result : Nat

def Site.message (s : Site) : List Swirl.Expr :=
  [c s.source, c s.arg, c s.depth, c s.result]

def Site.member (w : Walk) (s : Site) (zeros : List Swirl.Expr)
    (reads : List Interaction := []) (splits : List Split := []) : Member :=
  { air := s.air, selector := s.selector, mult := s.mult, bus := w.bus, message := s.message,
    zeros, reads := exprRecord s.selector s.source :: reads,
    splits := natural s.selector s.depth :: splits }

def Site.split (s : Site) (value : Swirl.Expr) (lo : Nat) : Split :=
  ⟨c s.selector, value, lo, lo + 1⟩

def same (w : Walk) (s : Site) (tag : F) : Member :=
  s.member w [eq s.selector (s.source+1) (k tag)]

def skip (w : Walk) (s : Site) (lo : Nat) : Member :=
  s.member w [] [] [s.split (c s.depth +ₑ c (s.source+5) *ₑ k (-1)) lo]

def below (w : Walk) (s : Site) (index lo : Nat) : Member :=
  s.member w [on s.selector (c (s.source+1)), eq s.selector (s.source+2) (c index)] []
    [natural s.selector index, s.split (k (-1) +ₑ c s.depth +ₑ c index *ₑ k (-1)) lo]

def literal (w : Walk) (s : Site) (natBit strBit : Nat) : Member :=
  let tag := c (s.source+1)
  s.member w (tagTests s.selector (k (-9) +ₑ tag) natBit (natBit+1) ++
    tagTests s.selector (k (-10) +ₑ tag) strBit (strBit+1) ++
    [on s.selector ((c natBit +ₑ c strBit) -ₑ k 1)])

abbrev Child := Nat × Nat × Bool

def childMessage (s : Site) (child : Child) : List Swirl.Expr :=
  [c child.1, c s.arg, if child.2.2 then k 1 +ₑ c s.depth else c s.depth, c child.2.1]

def compound (w : Walk) (s : Site) (tag : F) (children : List Child) : Member :=
  let fields := if tag == 8 then 4 else 2
  let childFields := (children.zipIdx fields).flatMap fun ((old, new, _), i) =>
    [eq s.selector (s.source+i) (c old), eq s.selector (s.result+i) (c new)]
  let projFields := if tag == 8 then
    [eq s.selector (s.result+2) (c (s.source+2)), eq s.selector (s.result+3) (c (s.source+3))]
    else []
  s.member w
    ([eq s.selector (s.source+1) (k tag), eq s.selector (s.result+1) (k tag)] ++
      childFields ++ projFields)
    (exprRecord s.selector s.result :: children.map (fun child =>
      need s.selector w.bus (childMessage s child)))

def oneEq := Site.member .one ⟨252, 0, 172, 20, 29, 17, 29⟩
  [on 0 (c 21), eq 0 22 (c 17)]

def oneGtSite : Site := ⟨238, 0, 198, 103, 124, 100, 115⟩
def oneGt := oneGtSite.member .one
  [on 0 (c 104), eq 0 105 (c 112), on 0 (c 116), eq 0 117 (k (-1) +ₑ c 112)]
  [exprRecord 0 115]
  [natural 0 112, oneGtSite.split (k (-1) +ₑ c 100 *ₑ k (-1) +ₑ c 112) 133]

def oneMembers : List Member :=
  [oneEq, oneGt, below .one ⟨253, 0, 183, 25, 37, 22, 25⟩ 34 46,
    same .one ⟨252, 1, 173, 20, 29, 17, 20⟩ 1,
    skip .one ⟨249, 0, 70, 7, 16, 4, 7⟩ 25,
    same .one ⟨253, 1, 184, 25, 34, 22, 25⟩ 2,
    same .one ⟨251, 0, 122, 10, 19, 7, 10⟩ 3,
    literal .one ⟨238, 1, 199, 103, 112, 100, 103⟩ 121 123,
    compound .one ⟨252, 2, 174, 38, 74, 35, 65⟩ 4 [(47, 56, false), (17, 26, false)],
    compound .one ⟨238, 2, 200, 121, 157, 118, 130⟩ 5 [(139, 148, false), (100, 109, true)],
    compound .one ⟨249, 1, 71, 25, 61, 22, 34⟩ 6 [(43, 52, false), (4, 13, true)],
    compound .one ⟨238, 3, 201, 121, 157, 118, 130⟩ 7
      [(139, 148, false), (166, 175, false), (100, 109, true)],
    compound .one ⟨238, 4, 202, 103, 139, 100, 112⟩ 8 [(121, 130, false)]]

def offset (s : Site) (j : Nat) : Swirl.Expr := c s.depth *ₑ k (-1) +ₑ c j
def fromEnd (s : Site) (j len : Nat) : Swirl.Expr :=
  k (-1) +ₑ c s.depth +ₑ c j *ₑ k (-1) +ₑ c len

def listVar (s : Site) (j lo : Nat) (zeros : List Swirl.Expr)
    (reads : List Interaction) (upper : Swirl.Expr) : Member :=
  s.member .list ([on s.selector (c (s.source+1)), eq s.selector (s.source+2) (c j)] ++ zeros)
    reads [natural s.selector j, s.split (offset s j) lo, s.split upper (lo+2)]

def hitSite : Site := ⟨238, 6, 204, 103, 131, 100, 115⟩
def highSite : Site := ⟨238, 7, 205, 103, 124, 100, 115⟩
def fvHitSite : Site := ⟨251, 2, 124, 10, 31, 7, 22⟩

def listHit := listVar hitSite 112 147 []
  [arrayRecord 6 131, need 6 8 [c 131, offset hitSite 112, c 138],
    need 6 197 [c 131, offset hitSite 112, c 124], need 6 166 [c 138, c 124, c 100, c 115]]
  (fromEnd hitSite 112 135)

def listHigh := listVar highSite 112 131
  [on 7 (c 116), eq 7 117 (c 112 +ₑ c 128 *ₑ k (-1))]
  [arrayRecord 7 124, exprRecord 7 115] (offset highSite 112 +ₑ c 128 *ₑ k (-1))

def listFvHit := listVar fvHitSite 19 45 [eq 2 23 (k 1)]
  [need 2 108 [c 38, c 31], arrayRecord 2 38, exprRecord 2 22,
    need 2 8 [c 38, fromEnd fvHitSite 19 42, c 22]]
  (fromEnd fvHitSite 19 42)

def listMembers : List Member :=
  [below .list ⟨238, 5, 203, 103, 115, 100, 103⟩ 112 122,
    listHit, listHigh,
    same .list ⟨238, 8, 206, 103, 112, 100, 103⟩ 1,
    skip .list ⟨238, 9, 207, 103, 112, 100, 103⟩ 119,
    same .list ⟨238, 10, 208, 103, 112, 100, 103⟩ 2,
    same .list ⟨253, 2, 185, 25, 34, 22, 25⟩ 3,
    literal .list ⟨238, 11, 209, 103, 112, 100, 103⟩ 119 121,
    compound .list ⟨250, 0, 71, 25, 61, 22, 52⟩ 4 [(34, 43, false), (4, 13, false)],
    compound .list ⟨238, 12, 210, 121, 157, 118, 130⟩ 5 [(139, 148, false), (100, 109, true)],
    compound .list ⟨238, 13, 211, 121, 157, 118, 130⟩ 6 [(139, 148, false), (100, 109, true)],
    compound .list ⟨238, 14, 212, 121, 157, 118, 130⟩ 7
      [(139, 148, false), (164, 173, false), (100, 109, true)],
    compound .list ⟨238, 15, 213, 103, 139, 100, 112⟩ 8 [(121, 130, false)],
    listFvHit]

def checkOne (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 165 oneMembers
def checkList (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 166 listMembers

def checkInventory (key : OracleCircuit) : Bool := checkOne key && checkList key

end VLean.K.Nested.Shift
