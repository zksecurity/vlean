import Proof.K.Judgment.Stuck.Inventory

/-! The Red and DefEq members of AIR 234, `group-evaluation-guards` in
`crates/vlean-circuit/src/groups.rs`. Members 0, 1 and 13 provide Red and
members 10, 11 and 12 provide DefEq in both modes. Members 2 to 9 are the
Stuck providers of `Proof.K.Judgment.Stuck`.

The polynomials and requests come from `Rule::delta_nat`,
`Rule::primitive_value`, `Rule::reduction_sides`, `Rule::congruence_sides`
and `Rule::delta_open` in `crates/vlean-circuit/src/rule/guard.rs` and from
`Rule::iota` in `crates/vlean-circuit/src/rule.rs`, written as they occur
in the exported AIR. Each list names only what the proofs
read. A DefEq member lists its mode 0 provider. The mode 1 provider has the
same message with mode 1 and is located by the routing inventory. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl
open LevelNorm (Member Split on eq need natural)
open Normal (record tagTests childDifference)
open Stuck (complement boolPoly gated child OptionalRed)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The record at `node` is the application of the records at `fn` and `arg`. -/
def app (sel node fn arg : Nat) : List Swirl.Expr :=
  [eq sel (node+1) (k 4), eq sel (node+2) (c fn), eq sel (node+3) (c arg)]

/-- `Rule::primitive_value`: the operator at `op` is the constant of the
slot record at `slot` at no universe levels, its NatOp class at `cls` is
binary, and the slot has a value and a type of one rank. The level array
record has its tag at `nil` and the four fields after it. The eliminator
flag follows `cls`, then the limbs of `cls - 1` and of `14 - cls`. -/
structure PrimitiveSite where
  slot : Nat
  op : Nat
  nil : Nat
  cls : Nat
  value : Nat
  type : Nat
  valueRank : Nat
  typeRank : Nat
  deriving DecidableEq

def PrimitiveSite.zeros (s : PrimitiveSite) (sel : Nat) : List Swirl.Expr :=
  [eq sel (s.op+1) (k 3), eq sel (s.op+2) (c s.slot), on sel (c s.nil),
    eq sel s.valueRank (c s.typeRank)]

def PrimitiveSite.reads (s : PrimitiveSite) (sel : Nat) : List Interaction :=
  [record sel 3 s.op 9, record sel 7 s.slot 24,
    need sel 6 [c (s.op+3), c s.nil, c (s.nil+1), c (s.nil+2), c (s.nil+3), c (s.nil+4)],
    need sel 147 [c s.slot, c s.cls, c (s.cls+1)],
    need sel 25 [c s.slot, c s.value, c s.valueRank],
    need sel 24 [c s.slot, k 0, c s.type, c s.typeRank],
    need sel 109 [c s.value, c (s.op+3), c s.value]]

def PrimitiveSite.splits (s : PrimitiveSite) (sel parent : Nat) : List Split :=
  [⟨c sel, k (-1) +ₑ c s.cls, s.cls+2, s.cls+3⟩,
    ⟨c sel, k 14 +ₑ c s.cls *ₑ k (-1), s.cls+4, s.cls+5⟩,
    child (c sel) parent s.valueRank, child (c sel) parent s.typeRank]

def leftSite : PrimitiveSite := ⟨32, 95, 136, 141, 113, 104, 147, 150⟩
def leftRed : OptionalRed := ⟨14, 122, 153, 156, true⟩

/-- `red-delta-nat-left`. Fields a 14, b 23, slot 32, e 56, e' 65, f 74,
f' 83, n 92, op 95, t 104, v 113, w 122, rank 131. -/
def deltaNatLeft : Member where
  air := 234
  selector := 0
  mult := 347
  bus := 20
  message := [c 56, c 65, c 131]
  zeros := leftSite.zeros 0 ++ leftRed.zeros 0 ++
    app 0 56 74 23 ++ app 0 74 95 14 ++ app 0 83 113 14 ++ app 0 65 83 23 ++
    [boolPoly 0 92, on 0 (c 61), on 0 (c 70)]
  reads := leftSite.reads 0 ++
    [record 0 3 56 9, record 0 3 65 9, record 0 3 74 9, record 0 3 83 9,
      leftRed.request 0, need 0 148 [c 122, c 92, c 159]]
  splits := leftSite.splits 0 131 ++
    [natural 0 131, leftRed.split 0 131, child (c 0) 131 159]

def rightSite : PrimitiveSite := ⟨50, 113, 154, 159, 131, 122, 165, 168⟩
def rightFirst : OptionalRed := ⟨23, 32, 171, 174, true⟩
def rightLiteral : OptionalRed := ⟨14, 32, 177, 180, true⟩
def rightSecond : OptionalRed := ⟨41, 140, 183, 186, true⟩

/-- `red-delta-nat-right`. Fields literal 14, a 23, a' 32, b 41, slot 50,
e 74, e' 83, f 92, f' 101, n 110, op 113, t 122, v 131, w 140, rank 149. -/
def deltaNatRight : Member where
  air := 234
  selector := 1
  mult := 348
  bus := 20
  message := [c 74, c 83, c 149]
  zeros := rightSite.zeros 1 ++ rightFirst.zeros 1 ++ rightLiteral.zeros 1 ++
    rightSecond.zeros 1 ++
    app 1 74 92 41 ++ app 1 92 113 23 ++ app 1 101 131 23 ++ app 1 83 101 41 ++
    [boolPoly 1 110, eq 1 15 (k 9), on 1 (c 79), on 1 (c 88)]
  reads := rightSite.reads 1 ++
    [record 1 3 14 9, record 1 3 74 9, record 1 3 83 9, record 1 3 92 9,
      record 1 3 101 9, rightFirst.request 1, rightLiteral.request 1,
      rightSecond.request 1, need 1 148 [c 140, c 110, c 189]]
  splits := rightSite.splits 1 149 ++
    [natural 1 149, rightFirst.split 1 149, rightLiteral.split 1 149,
      rightSecond.split 1 149, child (c 1) 149 189]

/-- The product of two expressions in the column `out`. -/
def product (sel : Nat) (x y : Swirl.Expr) (out : Nat) : Swirl.Expr :=
  on sel (x *ₑ y -ₑ c out)

/-- `Spec::is_zero` of `value` under `gate`. The indicator is at `bit` and
the inverse witness after it. The two products have their own columns. -/
def gatedTests (sel : Nat) (gate value : Swirl.Expr) (bit prod : Nat) : List Swirl.Expr :=
  [(c sel *ₑ gate) *ₑ c prod, (c sel *ₑ gate) *ₑ (c (prod+1) -ₑ complement bit),
    product sel value (c bit) prod, product sel value (c (bit+1)) (prod+1)]

/-- The part of `Rule::primitive` below the tests of the function kind.
`applied` and the column three after it hold whether the function is an
application or a constant under the gate of the site. The fields of the
function are at `fx` and `fx + 1`. The eight products of the four gated
tests start at `prod`. -/
structure ClassSite where
  applied : Nat
  fx : Nat
  prod : Nat
  deriving DecidableEq

namespace ClassSite
variable (s : ClassSite)

def constant := s.applied + 3
def op := s.applied + 4
def opInd := s.applied + 12
def binary := s.applied + 14
def slotB := s.applied + 15
def slotC := s.applied + 16
def levelsB := s.applied + 17
def levelsC := s.applied + 18
def array := s.applied + 19
def nilInd := s.applied + 24
def cls := s.applied + 26
def noneInd := s.applied + 28
def succInd := s.applied + 30
def binaryNil := s.applied + 32
def binaryOut := s.applied + 33
def constNil := s.applied + 34
def unaryOut := s.applied + 35
def candidate : Swirl.Expr := c s.constant +ₑ c s.binary

def zeros (sel : Nat) : List Swirl.Expr :=
  boolPoly sel s.applied ::
  gatedTests sel (c s.applied) (k (-3) +ₑ c s.op) s.opInd s.prod ++
  [product sel (c s.applied) (c s.opInd) s.binary,
    product sel (c s.binary) (c (s.op+1)) s.slotB,
    product sel (c s.constant) (c s.fx) s.slotC,
    product sel (c s.binary) (c (s.op+2)) s.levelsB,
    product sel (c s.constant) (c (s.fx+1)) s.levelsC] ++
  gatedTests sel s.candidate (c s.array) s.nilInd (s.prod+2) ++
  gatedTests sel s.candidate (c s.cls) s.noneInd (s.prod+4) ++
  gatedTests sel s.candidate (k (-15) +ₑ c s.cls) s.succInd (s.prod+6) ++
  [product sel (c s.binary) (c s.nilInd) s.binaryNil,
    product sel (c s.binaryNil)
      ((k 1 +ₑ c s.noneInd *ₑ k (-1)) +ₑ c s.succInd *ₑ k (-1)) s.binaryOut,
    product sel (c s.constant) (c s.nilInd) s.constNil,
    product sel (c s.constNil) (c s.succInd) s.unaryOut]

def reads (sel : Nat) : List Interaction :=
  [gated sel (c s.applied) 3 [c s.fx, c s.op, c (s.op+1), c (s.op+2), c (s.op+3),
      c (s.op+4), c (s.op+5), c (s.op+6), c (s.op+7)],
    gated sel s.candidate 6 [c s.levelsB +ₑ c s.levelsC, c s.array, c (s.array+1),
      c (s.array+2), c (s.array+3), c (s.array+4)],
    gated sel s.candidate 147 [c s.slotB +ₑ c s.slotC, c s.cls, c (s.cls+1)]]

end ClassSite

/-- `Rule::primitive` under the selector: the function record is at `fn`
and the test of its kind against APP starts at `ind`. -/
structure TopSite where
  fn : Nat
  ind : Nat
  prod : Nat
  deriving DecidableEq

def TopSite.inner (s : TopSite) : ClassSite := ⟨s.ind+2, s.fn+2, s.prod⟩

def TopSite.zeros (s : TopSite) (sel : Nat) : List Swirl.Expr :=
  tagTests sel (k (-4) +ₑ c (s.fn+1)) s.ind (s.ind+1) ++
  tagTests sel (k (-3) +ₑ c (s.fn+1)) (s.ind+3) (s.ind+4) ++
  [eq sel s.ind (c (s.ind+2)), eq sel (s.ind+3) (c (s.ind+5))] ++ s.inner.zeros sel

def TopSite.reads (s : TopSite) (sel : Nat) : List Interaction :=
  record sel 3 s.fn 9 :: s.inner.reads sel

/-- `Rule::subject_primitive`: the subject record is at `node`. The test of
its kind against APP starts at `ind`, then come the gate of the function
record, the eight fields of that record and the tests of its kind. -/
structure SubjectSite where
  node : Nat
  ind : Nat
  prod : Nat
  deriving DecidableEq

def SubjectSite.gate (s : SubjectSite) := s.ind + 2
def SubjectSite.inner (s : SubjectSite) : ClassSite := ⟨s.ind+13, s.ind+4, s.prod+4⟩

def SubjectSite.zeros (s : SubjectSite) (sel : Nat) : List Swirl.Expr :=
  tagTests sel (k (-4) +ₑ c (s.node+1)) s.ind (s.ind+1) ++
  gatedTests sel (c s.gate) (k (-4) +ₑ c (s.ind+3)) (s.ind+11) s.prod ++
  gatedTests sel (c s.gate) (k (-3) +ₑ c (s.ind+3)) (s.ind+14) (s.prod+2) ++
  [eq sel s.ind (c s.gate), boolPoly sel s.gate,
    product sel (c s.gate) (c (s.ind+11)) (s.ind+13),
    product sel (c s.gate) (c (s.ind+14)) (s.ind+16)] ++ s.inner.zeros sel

def SubjectSite.reads (s : SubjectSite) (sel : Nat) : List Interaction :=
  record sel 3 s.node 9 ::
  gated sel (c s.gate) 3 [c (s.node+2), c (s.ind+3), c (s.ind+4), c (s.ind+5), c (s.ind+6),
    c (s.ind+7), c (s.ind+8), c (s.ind+9), c (s.ind+10)] :: s.inner.reads sel

/-- `Rule::safe_premise`: the NatSafe request of an optional site, and the
polynomial that makes it present where `need` holds. -/
def safeRequest (s : OptionalRed) (sel : Nat) : Interaction :=
  gated sel s.gate 149 [c s.input, c s.output, c s.rank]

def safeNeed (s : OptionalRed) (sel : Nat) (need : Swirl.Expr) : Swirl.Expr :=
  (c sel *ₑ need) *ₑ (s.gate -ₑ k 1)

/-- `Rule::defeq_optional`: the DefEq request of an optional site in the
mode of the column `strict`. -/
def equalRequest (s : OptionalRed) (sel strict : Nat) : Interaction :=
  gated sel s.gate 21 [c s.input, c s.output, c strict, c s.rank]

/-- A Normal request at stage 2 under `gate`, with its rank at `rank`. -/
def normalRequest (sel : Nat) (gate : Swirl.Expr) (subject rank : Nat) : Interaction :=
  gated sel gate 155 [c subject, k 2, c rank]

/-- `x ∨ y` of two Boolean columns with their product at `both`. -/
def either (x y both : Nat) : Swirl.Expr := (c x +ₑ c y) +ₑ c both *ₑ k (-1)

/-- Neither output of a classification holds. -/
def unclassified (s : ClassSite) : Swirl.Expr :=
  (k 1 +ₑ c s.binaryOut *ₑ k (-1)) +ₑ c s.unaryOut *ₑ k (-1)

def appFunctions : OptionalRed := ⟨56, 65, 101, 104, true⟩
def appArguments : OptionalRed := ⟨77, 86, 107, 110, true⟩
def appLeft : TopSite := ⟨56, 113, 364⟩
def appRight : TopSite := ⟨65, 151, 372⟩
def appSafeLeft : OptionalRed := ⟨14, 26, 198, 201, true⟩
def appSafeRight : OptionalRed := ⟨35, 47, 204, 207, true⟩

/-- `defeq-app-ev`. Fields a 14, a_normal 23, a_safe 26, b 35, b_normal 44,
b_safe 47, f 56, g 65, strict 74, x 77, y 86, rank 95. Column 100 is the
strict flag as a gate. -/
def appEv : Member where
  air := 234
  selector := 11
  mult := 359
  bus := 21
  message := [c 14, c 35, k 0, c 95]
  zeros := appLeft.zeros 11 ++ appRight.zeros 11 ++ appFunctions.zeros 11 ++
    appArguments.zeros 11 ++ appSafeLeft.zeros 11 ++ appSafeRight.zeros 11 ++
    app 11 14 56 77 ++ app 11 35 65 86 ++
    tagTests 11 (c 20) 190 191 ++ tagTests 11 (c 41) 192 193 ++
    [boolPoly 11 74, eq 11 74 (c 100), on 11 (c 19), on 11 (c 40),
      product 11 (c 150) (c 188) 189, product 11 (c 190) (c 192) 194,
      product 11 (c 194) (c 100) 195,
      product 11 ((c 148 +ₑ c 150) +ₑ c 189 *ₑ k (-1)) (either 100 194 195) 196,
      product 11 ((c 186 +ₑ c 188) +ₑ c 189 *ₑ k (-1)) (either 100 194 195) 197,
      safeNeed appSafeLeft 11 (c 196), safeNeed appSafeRight 11 (c 197)]
  reads := appLeft.reads 11 ++ appRight.reads 11 ++
    [record 11 3 14 9, record 11 3 35 9, equalRequest appFunctions 11 100,
      equalRequest appArguments 11 100, safeRequest appSafeLeft 11,
      safeRequest appSafeRight 11, normalRequest 11 (unclassified appLeft.inner) 14 210,
      normalRequest 11 (unclassified appRight.inner) 35 213]
  splits := [natural 11 95, appFunctions.split 11 95, appArguments.split 11 95,
    appSafeLeft.split 11 95, appSafeRight.split 11 95,
    child (c 11 *ₑ unclassified appLeft.inner) 95 210,
    child (c 11 *ₑ unclassified appRight.inner) 95 213]

/-- Neither the tail nor the proof branch of `defeq-red-ev` is taken. -/
def redFinal : Swirl.Expr := (k 1 +ₑ c 113 *ₑ k (-1)) +ₑ c 117 *ₑ k (-1)

def redTail : OptionalRed := ⟨41, 50, 111, 114, true⟩
def redFull : OptionalRed := ⟨50, 59, 118, 121, true⟩
def redSubject : SubjectSite := ⟨59, 124, 364⟩
def redSafe : OptionalRed := ⟨59, 71, 185, 188, true⟩
def redSort : OptionalRed := ⟨23, 90, 203, 206, true⟩

/-- `defeq-red-ev`. Fields P 14, S 23, a 32, a' 41, b 50, b_full 59,
b_normal 68, b_safe 71, l 80, proof 87, sort_l 90, strict 99, rank 102.
Column 107 is the strict flag and column 117 the proof flag as gates.
Column 178 holds whether `a` is a NAT record with a digit, column 182
whether the row is lazy and `b_full` has a free variable. -/
def redEv : Member where
  air := 234
  selector := 10
  mult := 357
  bus := 21
  message := [c 32, c 50, k 0, c 102]
  zeros := redTail.zeros 10 ++ redFull.zeros 10 ++ redSubject.zeros 10 ++ redSafe.zeros 10 ++
    redSort.zeros 10 ++ tagTests 10 (k (-9) +ₑ c 33) 174 175 ++ tagTests 10 (c 34) 176 177 ++
    tagTests 10 (c 65) 180 181 ++
    [boolPoly 10 99, eq 10 99 (c 107), boolPoly 10 87, eq 10 87 (c 117),
      (c 10 *ₑ c 117) *ₑ (complement 113 -ₑ k 1),
      (c 10 *ₑ (c 113 +ₑ c 117)) *ₑ (c 59 -ₑ c 50),
      product 10 redFinal (c 170 +ₑ c 172) 173,
      product 10 (c 174) (complement 176) 178,
      product 10 (c 172) (c 178) 179,
      product 10 (complement 107) (complement 180) 182,
      product 10 redFinal ((c 170 +ₑ c 172) +ₑ c 179 *ₑ k (-1)) 183,
      product 10 (c 183) (c 182) 184,
      safeNeed redSafe 10 (c 183 +ₑ c 184 *ₑ k (-1)),
      (c 10 *ₑ complement 117) *ₑ (c 23 -ₑ c 90),
      (c 10 *ₑ c 117) *ₑ (c 209 -ₑ k 2),
      (c 10 *ₑ c 117) *ₑ (c 210 -ₑ c 80),
      (c 10 *ₑ c 117) *ₑ c 217,
      on 10 (c 37), on 10 (c 55)]
  reads := redSubject.reads 10 ++
    [record 10 3 32 9, record 10 3 50 9, need 10 20 [c 32, c 41, c 108],
      equalRequest redTail 10 107, redFull.request 10, safeRequest redSafe 10,
      normalRequest 10 (redFinal +ₑ c 173 *ₑ k (-1)) 59 191,
      gated 10 (c 117) 155 [c 50, k 1, c 194],
      gated 10 (c 117) 19 [c 50, c 14, c 197],
      gated 10 (c 117) 19 [c 14, c 23, c 200],
      redSort.request 10,
      gated 10 (c 117) 3 [c 90, c 209, c 210, c 211, c 212, c 213, c 214, c 215, c 216],
      gated 10 (c 117) 4 [c 80, c 217, c 218, c 219, c 220, c 221, c 222]]
  splits := [natural 10 102, child (c 10) 102 108, redTail.split 10 102, redFull.split 10 102,
    redSafe.split 10 102, child (c 10 *ₑ (redFinal +ₑ c 173 *ₑ k (-1))) 102 191,
    child (c 10 *ₑ c 117) 102 194, child (c 10 *ₑ c 117) 102 197,
    child (c 10 *ₑ c 117) 102 200, redSort.split 10 102]

def openSite : PrimitiveSite := ⟨69, 93, 129, 134, 114, 105, 140, 143⟩
def openRest : OptionalRed := ⟨23, 39, 150, 153, true⟩
def openFull : OptionalRed := ⟨39, 48, 156, 159, true⟩
def openSubject : SubjectSite := ⟨48, 162, 364⟩
def openSafe : OptionalRed := ⟨48, 60, 219, 222, true⟩

/-- `defeq-delta-nat`. Fields a 14, a' 23, args 32, b 39, b_full 48,
b_normal 57, b_safe 60, slot 69, op 93, strict 102, t 105, v 114, rank 123.
Column 128 is the strict flag as a gate and column 148 holds whether there
are two arguments. -/
def deltaOpen : Member where
  air := 234
  selector := 12
  mult := 361
  bus := 21
  message := [c 14, c 39, k 0, c 123]
  zeros := openSite.zeros 12 ++ openRest.zeros 12 ++ openFull.zeros 12 ++
    openSubject.zeros 12 ++ openSafe.zeros 12 ++ tagTests 12 (k (-2) +ₑ c 36) 148 149 ++
    tagTests 12 (c 20) 212 213 ++ tagTests 12 (c 54) 214 215 ++
    [boolPoly 12 102, eq 12 102 (c 128),
      on 12 ((c 208 +ₑ c 210) -ₑ c 211),
      product 12 (c 212) (c 214) 216,
      (c 12 *ₑ c 148) *ₑ c 216, (c 12 *ₑ c 148) *ₑ c 128,
      product 12 (c 216) (c 128) 217,
      product 12 (c 208 +ₑ c 210) ((c 128 +ₑ c 216) +ₑ c 217 *ₑ k (-1)) 218,
      safeNeed openSafe 12 (c 218),
      on 12 (c 19), on 12 (c 44)]
  reads := openSite.reads 12 ++ openSubject.reads 12 ++
    [record 12 3 14 9, record 12 3 39 9, record 12 5 32 7,
      need 12 61 [c 93, c 32, c 14], need 12 61 [c 114, c 32, c 23],
      equalRequest openRest 12 128, openFull.request 12, safeRequest openSafe 12,
      normalRequest 12 (complement 211) 48 225]
  splits := openSite.splits 12 123 ++
    [natural 12 123, ⟨c 12, k 2 +ₑ c 36 *ₑ k (-1), 146, 147⟩, openRest.split 12 123,
      openFull.split 12 123, openSafe.split 12 123,
      child (c 12 *ₑ complement 211) 123 225]

/-- The eight columns of a digest from `start`. -/
def digestCols (start : Nat) : List Swirl.Expr := (List.range' start 8).map c

/-- The output of a compression request: the digest at `out` minus the
left input at `left`, cell by cell. -/
def feedForward (out left : Nat) : List Swirl.Expr :=
  [c left *ₑ k (-1) +ₑ c out, c (left+1) *ₑ k (-1) +ₑ c (out+1),
    c (left+2) *ₑ k (-1) +ₑ c (out+2), c (left+3) *ₑ k (-1) +ₑ c (out+3),
    c (left+4) *ₑ k (-1) +ₑ c (out+4), c (left+5) *ₑ k (-1) +ₑ c (out+5),
    c (left+6) *ₑ k (-1) +ₑ c (out+6), c (left+7) *ₑ k (-1) +ₑ c (out+7)]

def etaMajorRed : OptionalRed := ⟨164, 72, 280, 283, false⟩

/-- The three compressions of the authenticated recursor rule: tag 71
with the field count, then the constructor's address, then the hash of
the rule. The digests are at 323, 331 and 339. -/
def itemHeader : Interaction :=
  need 13 2 (List.replicate 8 (k 0) ++ (k 71 :: c 118 :: List.replicate 6 (k 0)) ++ digestCols 323)

def itemAddress : Interaction :=
  need 13 2 (digestCols 323 ++ digestCols 305 ++ feedForward 331 323)

def itemRule : Interaction :=
  need 13 2 (digestCols 331 ++ digestCols 315 ++ feedForward 339 331)

/-- `red-iota-eta`, `Rule::iota("iota-eta")`. Fields args 14,
before_major 21, certificate 28, ctor_args 31, ctor_head 38, ctor_prefix 47,
e 54, e_prime 63, eta_target 72, family_slot 81, field_app 105, fields 114,
head 121, indices 130, j 137, k 140, major 164, major_reduced 173,
ordinal 182, prefix 185, prefix_app 192, r 201, rec_tail 225, rhs 234,
rhs_shifted 243, tail 252, through_major 259, us 266, rank 272. Column 277
is the rank of the recursor data, 292 of the constructor data, 295 of the
recursor type and 300 of the firing premise. Column 298 gates the positive
former and column 299 the certificate. -/
def iotaEta : Member where
  air := 234
  selector := 13
  mult := 363
  bus := 20
  message := [c 54, c 63, c 272]
  zeros := etaMajorRed.zeros 13 ++
    [eq 13 122 (k 3), eq 13 123 (c 201), eq 13 124 (c 266), eq 13 202 (k 6),
      eq 13 270 (c 203), eq 13 260 (k 1), eq 13 261 (c 21), eq 13 262 (c 164),
      eq 13 39 (k 3), eq 13 40 (c 140), eq 13 141 (k 5), eq 13 295 (c 277),
      boolPoly 13 28, on 13 (complement 28 -ₑ c 298), eq 13 28 (c 299),
      on 13 (c 239), on 13 (c 240), on 13 (c 59), on 13 (c 68)]
  reads := [record 13 3 54 9, record 13 3 63 9, record 13 3 121 9, record 13 3 38 9,
    record 13 3 234 9, record 13 7 201 24, record 13 7 140 24, record 13 5 185 7,
    record 13 5 130 7, record 13 5 259 7, record 13 5 47 7, record 13 5 114 7,
    record 13 6 266 6,
    need 13 15 [c 54, c 121, c 14], need 13 81 [c 201, c 189, c 134, c 277],
    need 13 60 [c 185, c 130, c 21], need 13 60 [c 259, c 252, c 14],
    etaMajorRed.request 13, need 13 90 [c 72, c 173, c 286], need 13 148 [c 72, k 1, c 289],
    need 13 127 [c 201, k 0], need 13 127 [c 140, k 0], need 13 128 [c 234, k 0],
    need 13 85 [c 140, c 51, c 118, c 292], need 13 24 [c 201, c 203, c 204, c 295],
    need 13 105 [c 204, c 263, c 225], need 13 86 [c 140, c 81, c 182],
    gated 13 (c 298) 157 [c 81, c 300],
    gated 13 (c 299) 160 [c 201, c 266, c 21, c 140, c 81, c 41, c 47, c 31, c 130, c 292,
      c 300],
    need 13 15 [c 173, c 38, c 31], need 13 60 [c 47, c 114, c 31],
    need 13 28 (c 140 :: digestCols 305), need 13 29 (c 234 :: digestCols 315),
    itemHeader, itemAddress, itemRule, need 13 82 (c 201 :: c 137 :: digestCols 339),
    need 13 109 [c 234, c 266, c 243], need 13 61 [c 243, c 185, c 192],
    need 13 61 [c 192, c 114, c 105], need 13 61 [c 105, c 252, c 63]]
  splits := [natural 13 272, etaMajorRed.split 13 272, child (c 13) 272 286,
    child (c 13) 272 289, child (c 13) 272 292, child (c 13) 272 295, child (c 13 *ₑ c 298) 272 300,
    ⟨c 13 *ₑ c 299, childDifference 272 300, 303, 304⟩,
    ⟨c 13, c 203 +ₑ c 241 *ₑ k (-1), 313, 314⟩]

def members : List Member :=
  [deltaNatLeft, deltaNatRight, redEv, appEv, deltaOpen, iotaEta]

/-- AIR 234 has the provider, the multiplicity gate, the polynomials, the
requests and the range checks of every listed member. The judgment routing
inventory places the providers of buses 20 and 21. -/
def checkInventory (key : OracleCircuit) : Bool :=
  members.all fun m => (key.circuit.airs[234]?).any m.matches

theorem matches_at {key : OracleCircuit} {m : Member} {a : Air}
    (checked : checkInventory key = true) (listed : m ∈ members)
    (airAt : key.circuit.airs[234]? = some a) : m.matches a = true := by
  have present := List.all_eq_true.mp checked m listed
  simpa only [airAt, Option.any_some] using present

end VLean.K.Judgment.Grouped
