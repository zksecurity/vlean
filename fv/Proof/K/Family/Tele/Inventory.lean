import Proof.K.Nested.Occur.IndMember

/-! The rules of docs/rules.md §9.3 in the exported key. AIR 216 holds the
two telescope rules, AIR 213 the type formation rule, and AIR 219 the
occurrence and annotation helpers that they request. The lists below name
the polynomials, requests and range checks that the proofs use, in the form
in which they occur in the exported AIRs.

Rust: `Rule::telescope` in `crates/vlean-circuit/src/rule.rs`, and
`Rule::family_type`, `Rule::annotation` in
`crates/vlean-circuit/src/rule/family.rs`. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record childDifference previous tagTests checkBus)
open Nested.Apps (exprRecord arrayRecord)
open Nested.Occur (or2 or3 kind)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A request that is made only when the column `gate` is one. -/
def gated (sel gate bus : Nat) (message : List Swirl.Expr) : Interaction :=
  ⟨bus, message, c sel *ₑ c gate, 1⟩

/-- A range check that applies only when `gate` is one. -/
def gatedSplit (sel : Nat) (gate value : Swirl.Expr) (lo : Nat) : Split :=
  ⟨c sel *ₑ gate, value, lo, lo + 1⟩

/-- An equation that applies only when `gate` is one. -/
def gatedEq (sel : Nat) (gate left right : Swirl.Expr) : Swirl.Expr :=
  (c sel *ₑ gate) *ₑ (left -ₑ right)

def bitPoly (sel bit : Nat) : Swirl.Expr := on sel (c bit *ₑ (k (-1) +ₑ c bit))

def no (bit : Nat) : Swirl.Expr := k 1 +ₑ c bit *ₑ k (-1)

/-- The step is skipped when two identifiers agree: `bit` tests the
difference and `gate` is the negated test. -/
def optional (sel : Nat) (difference : Swirl.Expr) (bit gate : Nat) : List Swirl.Expr :=
  tagTests sel difference bit (bit + 1) ++ [on sel (no bit -ₑ c gate)]

/-- A stored array whose last entry is `entry` and whose earlier part is `prior`. -/
def snocOf (sel start prior entry : Nat) : List Swirl.Expr :=
  [eq sel (start + 1) (k 1), eq sel (start + 2) (c prior), eq sel (start + 3) (c entry)]

/-! ### The telescope, AIR 216 -/

def telescopeMessage (t block params raw start xs domains result rank : Nat) : List Swirl.Expr :=
  [c t, c block, c params, c raw, c start, c xs, c domains, c result, c rank]

def telescopeNil : Member where
  air := 216
  selector := 0
  mult := 266
  bus := 76
  message := telescopeMessage 29 2 19 26 16 38 9 29 45
  zeros := [on 0 (c 26 *ₑ (k (-1) +ₑ c 26)), on 0 (c 39), on 0 (c 10), on 0 (c 34)]
  reads := [arrayRecord 0 2, arrayRecord 0 9, arrayRecord 0 19, exprRecord 0 29, arrayRecord 0 38]
  splits := [natural 0 16, natural 0 26, natural 0 45, ⟨c 0, previous 45, 48, 49⟩]

/-- Both sort checks of the snoc rule: a check, a reduction that is skipped
when its two sides agree, and the sort at the end. -/
def sortStep (term type sort check red gate skip on' : Nat) : List Interaction :=
  [gated 1 gate 18 [c term, c type, c check], gated 1 on' 20 [c type, c sort, c red],
    gated 1 gate 3 (c sort :: (List.range' skip 8).map c)]

def telescopeSnoc : Member where
  air := 216
  selector := 1
  mult := 267
  bus := 76
  message := telescopeMessage 165 63 118 141 101 183 91 144 190
  zeros := [bitPoly 1 141, eq 1 126 (k 6), eq 1 127 (c 2), eq 1 128 (c 70)] ++
    optional 1 (c 79 +ₑ c 125 *ₑ k (-1)) 198 200 ++
    optional 1 (c 2 +ₑ c 29 *ₑ k (-1)) 204 206 ++
    optional 1 (c 38 *ₑ k (-1) +ₑ c 47) 221 223 ++
    optional 1 (c 11 *ₑ k (-1) +ₑ c 20) 248 250 ++
    [gatedEq 1 (c 206) (c 210) (k 2), gatedEq 1 (no 206) (c 47) (c 38),
      gatedEq 1 (c 236) (c 237) (k 2), gatedEq 1 (no 236) (c 20) (c 11)] ++
    optional 1 (c 101) 227 229 ++
    [(c 1 *ₑ c 229) *ₑ c 268, on 1 (c 230 *ₑ (k (-1) +ₑ c 230) -ₑ c 268),
      on 1 (c 229 *ₑ c 230 -ₑ c 231), on 1 (c 229 *ₑ no 230 -ₑ c 236), eq 1 98 (c 236),
      eq 1 141 (c 254), gatedEq 1 (c 254) (c 79) (c 125),
      bitPoly 1 153, eq 1 153 (c 255), gatedEq 1 (no 255) (c 156) (c 29)] ++
    snocOf 1 91 134 2 ++ snocOf 1 56 104 174 ++ snocOf 1 183 111 174 ++
    [on 1 (c 105), eq 1 175 (k 1), eq 1 176 (c 88), eq 1 177 (c 29), on 1 (c 170), on 1 (c 149)]
  reads := [exprRecord 1 2, exprRecord 1 11, exprRecord 1 20, exprRecord 1 29, exprRecord 1 38,
      exprRecord 1 47, arrayRecord 1 56, arrayRecord 1 63, exprRecord 1 70, exprRecord 1 79,
      arrayRecord 1 91, arrayRecord 1 104, arrayRecord 1 111, arrayRecord 1 118, exprRecord 1 125,
      arrayRecord 1 134, exprRecord 1 144, exprRecord 1 156, exprRecord 1 165, exprRecord 1 174,
      arrayRecord 1 183,
      need 1 76 (telescopeMessage 165 63 118 141 101 111 134 79 195),
      gated 1 200 20 [c 79, c 125, c 201], gated 1 206 21 [c 2, c 29, k 0, c 207]] ++
    sortStep 29 47 38 218 224 206 210 223 ++ sortStep 2 20 11 245 251 236 237 250 ++
    [gated 1 255 8 [c 118, c 115, c 174], gated 1 255 47 [c 2, c 63, k 0],
      need 1 79 [c 2, c 156], need 1 10 [c 70, c 56, k 0, c 144]]
  splits := [natural 1 88, natural 1 98, natural 1 101, natural 1 141, natural 1 153, natural 1 190,
    ⟨c 1, previous 190, 193, 194⟩, ⟨c 1, childDifference 190 195, 196, 197⟩,
    gatedSplit 1 (c 200) (childDifference 190 201) 202,
    gatedSplit 1 (c 206) (childDifference 190 207) 208,
    gatedSplit 1 (c 206) (childDifference 190 218) 219,
    gatedSplit 1 (c 223) (childDifference 190 224) 225,
    gatedSplit 1 (c 236) (childDifference 190 245) 246,
    gatedSplit 1 (c 250) (childDifference 190 251) 252,
    gatedSplit 1 (c 231) (k (-2) +ₑ c 101 +ₑ c 115 *ₑ k (-1)) 232,
    gatedSplit 1 (c 229 +ₑ c 231 *ₑ k (-1)) (k 1 +ₑ c 101 *ₑ k (-1) +ₑ c 115) 234,
    gatedSplit 1 (c 255) (k (-1) +ₑ c 115 *ₑ k (-1) +ₑ c 122) 256,
    gatedSplit 1 (no 255) (c 115 +ₑ c 122 *ₑ k (-1)) 258,
    ⟨c 1, c 88 +ₑ c 117 *ₑ k (-1), 260, 261⟩, ⟨c 1, c 88 +ₑ c 171 *ₑ k (-1), 262, 263⟩,
    ⟨c 1, c 88 +ₑ c 131 *ₑ k (-1), 264, 265⟩]

def telescopeMembers : List Member := [telescopeNil, telescopeSnoc]

/-! ### Type formation, AIR 213 -/

def formation : Member where
  air := 213
  selector := 3
  mult := 477
  bus := 65
  message := [c 17, c 24, c 60, c 72]
  zeros := [eq 3 25 (k 4), eq 3 31 (c 60), eq 3 49 (k 3), eq 3 50 (c 24), on 3 (c 80),
    eq 3 64 (k 2)] ++ optional 3 (c 8 +ₑ c 63 *ₑ k (-1)) 85 87
  reads := [exprRecord 3 8, arrayRecord 3 17, record 3 7 24 24, exprRecord 3 48, exprRecord 3 63,
    need 3 6 [c 51, c 77, c 78, c 79, c 80, c 81],
    need 3 8 [c 17, c 57, c 48], need 3 59 [k 1, c 17, c 72, c 60], need 3 67 [c 17, c 72, c 60],
    need 3 47 [c 27, c 17, k 0], need 3 18 [c 27, c 8, c 82], gated 3 87 20 [c 8, c 63, c 88]]
  splits := [natural 3 57, natural 3 60, natural 3 72, ⟨c 3, previous 72, 75, 76⟩,
    ⟨c 3, childDifference 72 82, 83, 84⟩, gatedSplit 3 (c 87) (childDifference 72 88) 89]

/-- The same row provides the type of the slot on bus 24. -/
def formationType : Member := { formation with mult := 476, bus := 24, message := [c 24, c 26, c 27, c 72] }

/-! ### Occurrences, AIR 219 -/

def occursRow (sel : Nat) (message : List Swirl.Expr) (zeros : List Swirl.Expr)
    (reads : List Interaction) : Member :=
  { air := 219, selector := sel, mult := 194 + sel, bus := 47, message, zeros, reads, splits := [] }

def occursNode (sel : Nat) (tag : F) : Member :=
  occursRow sel [c 45, c 38, c 35]
    ([kind sel 45 tag, eq sel 47 (c 17), eq sel 48 (c 26)] ++ or2 sel 54 57 60 35)
    [exprRecord sel 45, need sel 47 [c 17, c 38, c 54], need sel 47 [c 26, c 38, c 57]]

def occursConst : Member :=
  occursRow 1 [c 51, c 20, c 17] [kind 1 51 3, eq 1 53 (c 27)]
    [exprRecord 1 51, need 1 46 [c 27, c 20, c 17]]

def occursLeaf : Member :=
  occursRow 3 [c 24, c 17, k 0]
    (tagTests 3 (c 25) 33 34 ++ tagTests 3 (k (-1) +ₑ c 25) 35 36 ++
      tagTests 3 (k (-2) +ₑ c 25) 37 38 ++ tagTests 3 (k (-9) +ₑ c 25) 39 40 ++
      tagTests 3 (k (-10) +ₑ c 25) 41 42 ++
      [on 3 (c 33 +ₑ c 35 +ₑ c 37 +ₑ c 39 +ₑ c 41 -ₑ k 1)])
    [exprRecord 3 24]

def occursProj : Member :=
  occursRow 4 [c 27, c 20, c 17] [kind 4 27 8, eq 4 31 (c 36)]
    [exprRecord 4 27, need 4 47 [c 31, c 20, c 17]]

def occursLet : Member :=
  occursRow 5 [c 45, c 38, c 35]
    ([kind 5 45 7, eq 5 47 (c 17), eq 5 48 (c 60), eq 5 49 (c 26)] ++ or3 5 54 57 69 72 73 35)
    [exprRecord 5 45, need 5 47 [c 17, c 38, c 54], need 5 47 [c 26, c 38, c 57],
      need 5 47 [c 60, c 38, c 69]]

def occursMembers : List Member :=
  [occursNode 0 4, occursConst, occursNode 2 5, occursLeaf, occursProj, occursLet, occursNode 6 6]

/-! ### Annotations, AIR 219 -/

def annotationRow (sel : Nat) (message : List Swirl.Expr) (zeros : List Swirl.Expr)
    (reads : List Interaction) (splits : List Split := []) : Member :=
  { air := 219, selector := sel, mult := 194 + sel, bus := 79, message, zeros, reads, splits }

/-- The difference between limb `i` of the slot's address and limb `i` of the
address committed at `params[base..]`, whose negation the setup stores. -/
def limb (base i : Nat) : Swirl.Expr := .param (base + (2 * i + 1)) +ₑ c (40 + i)

/-- The comparison of the slot's address and arity with one committed
annotation. The registers of limb `i` start at `bits + 3 * i`: a test, its
inverse, and the conjunction so far. -/
def digestTest (sel base bits aux : Nat) : List Swirl.Expr :=
  tagTests sel (limb base 0) bits (bits + 1) ++ [on sel (c bits -ₑ c (bits + 2))] ++
  (List.range 7).flatMap fun i =>
    [(c sel *ₑ c (bits + 3 * i + 2)) *ₑ c (aux + 2 * i),
      (c sel *ₑ c (bits + 3 * i + 2)) *ₑ (c (aux + 2 * i + 1) -ₑ no (bits + 3 * i + 3)),
      on sel (c (bits + 3 * i + 2) *ₑ c (bits + 3 * i + 3) -ₑ c (bits + 3 * i + 5)),
      on sel (limb base (i + 1) *ₑ c (bits + 3 * i + 3) -ₑ c (aux + 2 * i)),
      on sel (limb base (i + 1) *ₑ c (bits + 3 * i + 4) -ₑ c (aux + 2 * i + 1))]

def arityTest (sel bits : Nat) (minus : F) : List Swirl.Expr :=
  tagTests sel (k minus +ₑ c 21) (bits + 24) (bits + 25) ++
    [on sel (c (bits + 23) *ₑ c (bits + 24) -ₑ c (bits + 26))]

/-- The four reserved annotations and the bit telling whether one applies. -/
def annotationTests (sel bits : Nat) : List Swirl.Expr :=
  digestTest sel 1552 bits 211 ++ arityTest sel bits (-2) ++
  digestTest sel 1584 (bits + 27) 225 ++ arityTest sel (bits + 27) (-2) ++
  digestTest sel 1616 (bits + 54) 239 ++ arityTest sel (bits + 54) (-1) ++
  digestTest sel 1648 (bits + 81) 253 ++ arityTest sel (bits + 81) (-1)

def annotationSum (bits : Nat) : Swirl.Expr :=
  c (bits + 26) +ₑ c (bits + 53) +ₑ c (bits + 80) +ₑ c (bits + 107)

def annotationOther : Member :=
  annotationRow 14 [c 24, c 24] (tagTests 14 (k (-3) +ₑ c 34) 42 43 ++ [on 14 (c 42)])
    [arrayRecord 14 17, exprRecord 14 24, exprRecord 14 33, need 14 15 [c 24, c 33, c 17]]

def annotationKeep : Member :=
  annotationRow 15 [c 48, c 48]
    ([eq 15 58 (k 3), eq 15 59 (c 24)] ++ annotationTests 15 66 ++ [on 15 (annotationSum 66)])
    [arrayRecord 15 17, record 15 7 24 24, exprRecord 15 48, exprRecord 15 57,
      need 15 15 [c 48, c 57, c 17]]

def annotationStep : Member :=
  annotationRow 16 [c 48, c 75]
    ([eq 16 58 (k 3), eq 16 59 (c 24)] ++ annotationTests 16 84 ++ [on 16 (annotationSum 84 -ₑ k 1)])
    [arrayRecord 16 17, record 16 7 24 24, exprRecord 16 48, exprRecord 16 57,
      need 16 15 [c 48, c 57, c 17], need 16 8 [c 17, k 0, c 66], need 16 79 [c 66, c 75]]
    [⟨c 16, childDifference 48 66, 192, 193⟩]

def annotationMembers : List Member := [annotationOther, annotationKeep, annotationStep]

/-! ### Checks -/

def checkTelescope (key : OracleCircuit) : Bool := checkBus key 76 telescopeMembers
def checkFormation (key : OracleCircuit) : Bool :=
  checkBus key 65 [formation] && (key.circuit.airs[213]?).any formationType.matches
def checkOccurs (key : OracleCircuit) : Bool := checkBus key 47 occursMembers
def checkAnnotation (key : OracleCircuit) : Bool := checkBus key 79 annotationMembers

/-- The buses that this development interprets. The other requests of these
rules use inventories that are checked elsewhere. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkTelescope key && checkFormation key && checkOccurs key && checkAnnotation key &&
    Nested.Occur.checkIndMember key

end VLean.K.Family.Tele
