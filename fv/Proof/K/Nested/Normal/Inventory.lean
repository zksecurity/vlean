import Proof.K.Nested.Occur.Inventory

/-! Provider layouts of the normalization buses of the nested public
certificate: NpHR 255, NpInert 256, NpHN 257, NpRigid 258, NpDef 259,
NpNorm 260, NpNonProof 261 and NpEndsSort 262.

Rust: `crates/vlean-circuit/src/rule/nested_public/infer.rs`, with the
selector allocation of `groups.rs`. Twenty-nine rules are members 7 to 35 of
the grouped AIR 243 and have their multiplicity in column `selector + 334`.
`hr-refl`, `hn` and `inert-pi` are members of the grouped AIRs 249, 252 and
253. Every member lays its schema fields out in alphabetical order: an
expression takes its identifier and eight record fields, an expression array
seven columns, a level array six, a level seven, a slot twenty-four, and a
natural its value and two limbs. The lists name only what the proofs read. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (tagTests childDifference)
open Apps (exprRecord)
open Occur (kind splitAt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A member of the grouped AIR 243. -/
def member (bus sel : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr := []) (reads : List Interaction := [])
    (splits : List Split := []) : Member :=
  { air := 243, selector := sel, mult := sel + 334, bus, message, zeros, reads, splits }

/-- The record of a level array: its identifier at `start` and five stored fields. -/
def levelsRecord (sel start : Nat) : Interaction := LevelNorm.array sel start

/-- A strictly smaller height: the parent and the child are naturals and
`parent - 1 - child` is ranged in the two columns from `limb`. -/
def below (sel parent child limb : Nat) : List Split :=
  [natural sel parent, natural sel child, splitAt sel (childDifference parent child) limb]

/-! ## NpHR: head reduction -/

/-- `hr-refl`. Fields e 4, h 13. -/
def hrRefl : Member :=
  { air := 249, selector := 3, mult := 73, bus := 255, message := [c 13, c 4, c 4],
    zeros := [], reads := [], splits := [] }

/-- `hr-beta`. Fields a 56, body 65, e 74, e2 83, h 92, l 95, t 104. -/
def hrBeta := member 255 7 [c 92, c 74, c 83]
  [kind 7 74 4, eq 7 76 (c 95), eq 7 77 (c 56), kind 7 95 5, eq 7 98 (c 65)]
  [exprRecord 7 74, exprRecord 7 95, need 7 165 [c 65, c 56, k 0, c 83]]

/-- `hr-zeta`. Fields body 56, e 65, e2 74, h 83, t 86, v 95. -/
def hrZeta := member 255 8 [c 83, c 65, c 74]
  [kind 8 65 7, eq 8 68 (c 95), eq 8 69 (c 56)]
  [exprRecord 8 65, need 8 165 [c 56, c 95, k 0, c 74]]

/-- `hr-app`. Fields a 56, e 65, e2 74, f 83, g 92, h 101, h_f 104. -/
def hrApp := member 255 9 [c 101, c 65, c 74]
  [kind 9 65 4, eq 9 67 (c 83), eq 9 68 (c 56), kind 9 74 4, eq 9 76 (c 92), eq 9 77 (c 56)]
  [exprRecord 9 65, exprRecord 9 74, need 9 255 [c 104, c 83, c 92]]
  (below 9 101 104 107)

/-- `hr-trans`. Fields e 56, e2 65, h 74, h_1 77, h_2 80, m 83. -/
def hrTrans := member 255 10 [c 74, c 56, c 65] []
  [need 10 255 [c 77, c 56, c 83], need 10 255 [c 80, c 83, c 65]]
  (below 10 74 77 92 ++ [natural 10 80, splitAt 10 (childDifference 74 80) 94])

def hrMembers : List Member := [hrRefl, hrBeta, hrZeta, hrApp, hrTrans]

/-! ## NpInert and NpRigid: the preimage guard

A guarded row reads the whole header of its block. From the column `p` of
`is_prop` the naturals follow three columns apart: k, large, n_aux, n_cls,
n_minors, n_p, n_recs, n_rules_tot, n_slots, n_tbls, nu, ps, q, rec_prefix,
recursive and s, then the record of the sort level. -/

def header (sel block first p : Nat) : Interaction :=
  need sel 222 [c block, c first, c (p+39), c (p+33), c (p+18), c (p+6), c (p+3), c (p+21),
    c (p+9), c (p+27), c (p+12), c (p+15), c (p+24), c (p+30), c (p+42), c (p+51), c p, c (p+45)]

/-- `ps` is a bit and the lower bound is `large` at `ps = 0` and zero at `ps = 1`. -/
def guardZeros (sel p lo : Nat) : List Swirl.Expr :=
  [on sel (c (p+36) *ₑ (k (-1) +ₑ c (p+36))),
   on sel ((k 1 +ₑ c (p+36) *ₑ k (-1)) *ₑ c (p+6) -ₑ c lo)]

/-- The stored universe parameters lie in `[lo, large + nu)`. -/
def guardRead (sel e p lo : Nat) : Interaction :=
  need sel 190 [c e, c lo, c (p+6) +ₑ c (p+33)]

/-- A guarded provider of `(block, first, s, ps, e)`. -/
def guarded (air sel mult bus block first p e lo : Nat) (zeros : List Swirl.Expr)
    (reads : List Interaction) : Member :=
  { air, selector := sel, mult, bus,
    message := [c block, c first, c (p+48), c (p+36), c e],
    zeros := zeros ++ guardZeros sel p lo,
    reads := reads ++ [header sel block first p, guardRead sel e p lo],
    splits := [natural sel (p+33)] }

/-- A row on a constructor of `e`: `inert-sort`, `inert-lam` and `rigid-pi`.
Fields block 56, e 63, first 72, is_prop 75, sort 126, lo 133. -/
def shapeRow (bus sel : Nat) (tag : F) (extra : List Interaction := []) : Member :=
  guarded 243 sel (sel + 334) bus 56 72 75 63 133 [kind sel 63 tag] (exprRecord sel 63 :: extra)

/-- `inert-pi`, a member of the grouped AIR 253. Fields block 22, e 29,
first 38, is_prop 41, sort 92, lo 99. -/
def inertPi : Member :=
  guarded 253 15 198 256 22 38 41 29 99 [kind 15 29 6] [exprRecord 15 29]

/-- A row on a free-variable head: `inert-fvar` and `rigid-fvar`. Fields
args 56, block 63, e 70, first 79, head 82, is_prop 91, sort 142, lo 149. -/
def fvarRow (bus sel : Nat) (extra : List Interaction := []) : Member :=
  guarded 243 sel (sel + 334) bus 63 79 91 70 149 [kind sel 82 1]
    ([exprRecord sel 82, need sel 15 [c 70, c 82, c 56]] ++ extra)

/-- A row on a constant head: `inert-family`, `inert-const` and
`rigid-family`. Fields args 56, block 63, c 70, e 94, first 103, head 106,
is_prop 115, sort 166, us 173, lo 179. -/
def constRow (bus sel : Nat) (family : F) (extra : List Interaction := []) : Member :=
  guarded 243 sel (sel + 334) bus 63 103 115 94 179 [kind sel 106 3, eq sel 108 (c 70)]
    ([exprRecord sel 106, need sel 15 [c 94, c 106, c 56],
      need sel 246 [c 63, c 103, c 163, c 70, k family]] ++ extra)

def inertMembers : List Member :=
  [shapeRow 256 11 2, shapeRow 256 12 5, inertPi, fvarRow 256 13, constRow 256 14 1,
    constRow 256 15 0]

def rigidMembers : List Member :=
  [shapeRow 258 16 6 [need 16 194 [c 63, k 0]], fvarRow 258 17 [need 17 194 [c 70, k 0]],
    constRow 258 18 1 [need 18 194 [c 94, k 0]]]

/-! ## NpHN: head normal forms -/

/-- `hn`, a member of the grouped AIR 252. Fields block 17, e 24, first 33,
h 36, h_r 39, nf 42, ps 51, s 54. -/
def hn : Member :=
  { air := 252, selector := 11, mult := 183, bus := 257,
    message := [c 17, c 33, c 54, c 51, c 36, c 24, c 42], zeros := [],
    reads := [need 11 255 [c 39, c 24, c 42], need 11 256 [c 17, c 33, c 54, c 51, c 42]],
    splits := [] }

def hnMembers : List Member := [hn]

/-! ## The stage bundle

`ps` is a bit with `low = 1 - ps` and `high = ps`. The bundle `b` is at most
two at `ps = 0`, and three or four at `ps = 1`. -/

def bundleZeros (sel ps low : Nat) : List Swirl.Expr :=
  [on sel (c ps *ₑ (k (-1) +ₑ c ps)), on sel (k 1 +ₑ c ps *ₑ k (-1) -ₑ c low),
   on sel (c ps -ₑ c (low+1))]

def bundleSplits (sel b low : Nat) : List Split :=
  [⟨c sel *ₑ c low, k 2 +ₑ c b *ₑ k (-1), low+2, low+3⟩,
   ⟨c sel *ₑ c (low+1), k (-3) +ₑ c b, low+4, low+5⟩,
   ⟨c sel *ₑ c (low+1), k 4 +ₑ c b *ₑ k (-1), low+6, low+7⟩]

/-! ## NpDef: stored definition unfoldings -/

/-- `def-stop`. Fields b 56, block 59, e 66, first 75, h 78, h_r 81, nf 84,
ps 93. -/
def defStop := member 259 19 [c 59, c 75, c 56, c 78, k 0, c 66, c 84]
  (bundleZeros 19 93 96)
  [need 19 255 [c 81, c 66, c 84], need 19 258 [c 59, c 75, c 56 +ₑ c 93 *ₑ k (-1), c 93, c 84]]
  (natural 19 56 :: bundleSplits 19 56 96)

/-- `def-delta`. Fields args 56, arity 63, b 66, block 69, c 76, e 100,
first 109, h 112, h_n 115, h_r 118, head 121, lvl 130, m 133, n 142,
next 145, nf 154, ps 163, type 166, unfolded 175, us 184, value 190. -/
def defDelta := member 259 20 [c 69, c 109, c 66, c 112, c 142, c 100, c 154]
  ([kind 20 121 3, eq 20 123 (c 76), eq 20 124 (c 184), eq 20 188 (c 63)] ++
    bundleZeros 20 163 199)
  [exprRecord 20 121, levelsRecord 20 184, need 20 255 [c 118, c 100, c 133],
    need 20 61 [c 121, c 56, c 133], need 20 243 [c 69, c 109, c 130, c 76, c 63, c 166, c 190],
    need 20 174 [c 190, c 184, c 175], need 20 61 [c 175, c 56, c 145],
    need 20 259 [c 69, c 109, c 66, c 115, k (-1) +ₑ c 142, c 145, c 154]]
  (below 20 112 115 209 ++
    [natural 20 142, splitAt 20 (k (-1) +ₑ c 142) 211, natural 20 66, natural 20 130,
      natural 20 63, splitAt 20 (c 66 +ₑ c 130 *ₑ k (-1) +ₑ c 163 *ₑ k (-1)) 213] ++
    bundleSplits 20 66 199)

def defMembers : List Member := [defStop, defDelta]

/-! ## NpNorm: bounded normalization -/

/-- `norm-hn`. Fields b 56, block 59, e 66, first 75, h 78, h_n 81, nf 84,
ps 93. -/
def normHn := member 260 21 [c 59, c 75, c 56, c 78, c 66, c 84]
  (bundleZeros 21 93 96)
  [need 21 257 [c 59, c 75, c 56 +ₑ c 93 *ₑ k (-1), c 93, c 81, c 66, c 84]]
  (natural 21 56 :: bundleSplits 21 56 96)

/-- `norm-def`. Fields b 56, block 59, e 66, first 75, h 78, h_d 81, n 84,
nf 87. -/
def normDef := member 260 22 [c 59, c 75, c 56, c 78, c 66, c 87] []
  [need 22 259 [c 59, c 75, c 56, c 81, c 84, c 66, c 87]]
  [natural 22 84, splitAt 22 (k 4096 +ₑ c 84 *ₑ k (-1)) 98]

def normMembers : List Member := [normHn, normDef]

/-! ## NpNonProof: non-proof heads -/

/-- A leaf decided by the constructor of `e`. Fields b 56, block 59, e 66,
first 75. -/
def nphLeaf (sel : Nat) (res : F) (guard : List Swirl.Expr) :=
  member 261 sel [c 59, c 75, c 56, c 66, k res] guard [exprRecord sel 66]

/-- `nph-fvar`. Fields b 56, block 59, e 66, first 75, i 78, res 81, ty 84. -/
def nphFvar := member 261 26 [c 59, c 75, c 56, c 66, c 81]
  [kind 26 66 1, eq 26 69 (c 84)] [exprRecord 26 66, need 26 262 [c 84, c 81]]

/-- `nph-const`. Fields arity 56, b 59, block 62, c 69, e 93, ends 102,
first 105, lvl 108, ps 111, res 114, type 117, us 126. Column 142 tests
`|us| = arity` and column 144 is its product with `ends`. -/
def nphConst := member 261 27 [c 62, c 105, c 59, c 93, c 114]
  ([kind 27 93 3, eq 27 95 (c 69), eq 27 96 (c 126)] ++
    tagTests 27 (c 56 *ₑ k (-1) +ₑ c 130) 142 143 ++
    [on 27 (c 142 *ₑ c 102 -ₑ c 144), eq 27 114 (c 144)] ++ bundleZeros 27 111 132)
  [exprRecord 27 93, levelsRecord 27 126, need 27 240 [c 62, c 105, c 108, c 69, c 56, c 117],
    need 27 262 [c 117, c 102]]
  ([natural 27 59, natural 27 108, natural 27 56,
      splitAt 27 (c 59 +ₑ c 108 *ₑ k (-1) +ₑ c 111 *ₑ k (-1)) 140] ++ bundleSplits 27 59 132)

/-- `nph-app`. Fields a 56, b 65, block 68, e 75, f 84, first 93, res 96. -/
def nphApp := member 261 28 [c 68, c 93, c 65, c 75, c 96]
  [kind 28 75 4, eq 28 77 (c 84)] [exprRecord 28 75, need 28 261 [c 68, c 93, c 65, c 84, c 96]]

/-- `nph-lam` and `nph-let`: the result of the body at `field`. Fields b 56,
block 59, body 66, e 75, first 84, res 87. -/
def nphBody (sel : Nat) (tag : F) (field : Nat) :=
  member 261 sel [c 59, c 84, c 56, c 75, c 87]
    [kind sel 75 tag, eq sel field (c 66)]
    [exprRecord sel 75, need sel 261 [c 59, c 84, c 56, c 66, c 87]]

def nphMembers : List Member :=
  [nphLeaf 23 1 [kind 23 66 2], nphLeaf 24 1 [kind 24 66 6],
    nphLeaf 25 1 [on 25 ((k (-9) +ₑ c 67) *ₑ (k (-10) +ₑ c 67))], nphFvar, nphConst, nphApp,
    nphBody 29 5 78, nphBody 30 7 79, nphLeaf 31 0 [kind 31 66 0], nphLeaf 32 0 [kind 32 66 8]]

/-! ## NpEndsSort: telescopes ending in a sort -/

/-- `ends-sort`. Field e 56. -/
def endsSort := member 262 33 [c 56, k 1] [kind 33 56 2] [exprRecord 33 56]

/-- `ends-pi`. Fields body 56, e 65, res 74, t 77. -/
def endsPi := member 262 34 [c 65, c 74] [kind 34 65 6, eq 34 68 (c 56)]
  [exprRecord 34 65, need 34 262 [c 56, c 74]]

/-- `ends-other`. Field e 56; columns 65 to 68 show that its kind is neither
a sort nor a `∀`. -/
def endsOther := member 262 35 [c 56, k 0]
  (Occur.excludedKind 35 56 2 65 ++ Occur.excludedKind 35 56 6 67) [exprRecord 35 56]

def endsMembers : List Member := [endsSort, endsPi, endsOther]

def checkHR (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 255 hrMembers
def checkInert (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 256 inertMembers
def checkHN (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 257 hnMembers
def checkRigid (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 258 rigidMembers
def checkDef (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 259 defMembers
def checkNorm (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 260 normMembers
def checkNonProof (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 261 nphMembers
def checkEndsSort (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 262 endsMembers

/-- The thirty-two providers of the eight buses. -/
def members : List Member :=
  hrMembers ++ inertMembers ++ hnMembers ++ rigidMembers ++ defMembers ++ normMembers ++
    nphMembers ++ endsMembers

end VLean.K.Nested.Normal
