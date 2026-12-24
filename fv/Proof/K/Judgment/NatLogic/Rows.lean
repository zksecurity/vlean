import Proof.K.Judgment.Arithmetic.Operands

/-! Row layouts for `group-nat-logic-shift` (AIR 225). The arithmetic
rules are in `rule/natural.rs` and `rule/shift.rs`. All polynomials,
messages and range splits used by the proofs are checked against the key. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatLogic
open Swirl LevelNorm
open Normal (Active record tagTests)
open Stuck (boolPoly)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def inv (i : Nat) : Swirl.Expr := k 1 +ₑ c i *ₑ k (-1)

def minus (i : Nat) : Swirl.Expr := c i *ₑ k (-1)

def strict (d : Swirl.Expr) (sel lo : Nat) : Split := ⟨c sel, d, lo, lo + 1⟩

/-- Only the absent branch needs its range split here. On the present
branch, the NatDigit request supplies the value at the actual index. -/
structure DigitSite where
  id : Nat
  value : Nat
  bit : Nat
  index : Swirl.Expr
  distance : Swirl.Expr
  mask : Swirl.Expr := k 1
  bitWitness : Option Nat := none

def DigitSite.masked (g : DigitSite) (bit : Nat) : Swirl.Expr :=
  if g.mask = k 1 then c bit else g.mask *ₑ c bit

def DigitSite.off (g : DigitSite) (bit : Nat) : Swirl.Expr :=
  if g.mask = k 1 then inv bit else g.mask +ₑ minus bit

def DigitSite.zeros (g : DigitSite) (sel : Nat) : List Swirl.Expr :=
  (match g.bitWitness with
   | none => [boolPoly sel g.bit]
   | some aux => [on sel (c g.bit *ₑ (k (-1) +ₑ c g.bit) -ₑ c aux),
       on sel g.mask *ₑ c aux]) ++
  [on sel (g.masked g.bit -ₑ c (g.bit + 1)),
   on sel (g.masked g.bit -ₑ c (g.bit + 6)),
   on sel (g.off (g.bit + 6)) *ₑ c g.value]

def DigitSite.absent (g : DigitSite) (sel : Nat) : Split :=
  ⟨on sel (g.off (g.bit + 1)), g.distance, g.bit + 4, g.bit + 5⟩

def DigitSite.request (g : DigitSite) (sel : Nat) : Interaction :=
  ⟨95, [c g.id, g.index, c g.value], on sel (c (g.bit + 6)), 1⟩

/-- An unmasked less-than flag, with both authenticated branches. -/
structure Comparison where
  bit : Nat
  lower : Swirl.Expr
  upper : Swirl.Expr

def Comparison.zeros (g : Comparison) (sel : Nat) : List Swirl.Expr :=
  [boolPoly sel g.bit, eq sel g.bit (c (g.bit + 1))]

def Comparison.splits (g : Comparison) (sel : Nat) : List Split :=
  [⟨on sel (c (g.bit + 1)), g.lower, g.bit + 2, g.bit + 3⟩,
   ⟨on sel (inv (g.bit + 1)), g.upper, g.bit + 4, g.bit + 5⟩]

def logicA : DigitSite := ⟨5, 23, 49, c 32, minus 7 +ₑ c 32, k 1, none⟩
def logicB : DigitSite := ⟨14, 26, 56, c 32, minus 16 +ₑ c 32, k 1, none⟩
def logicV : DigitSite := ⟨38, 29, 63, c 32, c 32 +ₑ minus 40, k 1, none⟩
def logicDigits : List DigitSite := [logicA, logicB, logicV]

def kindTest (op : Nat) : Swirl.Expr :=
  if op = 0 then c 35 else k (-ofNat op) +ₑ c 35

def logicOp (op : Nat) : Swirl.Expr :=
  match op with
  | 0 => Arithmetic.pack 118 23
  | 1 => Arithmetic.scaledAfter (c 23 +ₑ c 26) 118 (-1) 23
  | _ => Arithmetic.scaledAfter (c 23 +ₑ c 26) 118 (-2) 23

def logicEquation (op : Nat) : List Swirl.Expr :=
  let bit := 142 + 3 * op
  tagTests 1 (kindTest op) bit (bit + 1) ++
  [eq 1 bit (c (bit + 2)), on 1 (c (bit + 2)) *ₑ (c 29 -ₑ logicOp op)]

def logicNil : Member where
  air := 225
  mult := 151
  selector := 0
  bus := 98
  message := [c 5, c 14, c 26, c 23, k 0]
  zeros := []
  reads := []
  splits := [natural 0 23, strict (k 2 +ₑ minus 23) 0 35]

def logicStep : Member where
  air := 225
  mult := 152
  selector := 1
  bus := 98
  message := [c 5, c 14, c 38, c 35, k 1 +ₑ c 32]
  zeros := [eq 1 6 (k 9), eq 1 15 (k 9), eq 1 39 (k 9)] ++
    logicDigits.flatMap (·.zeros 1) ++
    (Arithmetic.Bits.zeros ⟨23, 70, 23⟩ 1) ++
    (Arithmetic.Bits.zeros ⟨26, 94, 23⟩ 1) ++
    ((List.range 24).map fun i => on 1 (c (70 + i) *ₑ c (94 + i) -ₑ c (118 + i))) ++
    [0, 1, 2].flatMap logicEquation
  reads := [record 1 3 5 9, record 1 3 14 9, record 1 3 38 9,
    need 1 98 [c 5, c 14, c 38, c 35, c 32]] ++ logicDigits.map (·.request 1)
  splits := [natural 1 32, natural 1 35, strict (k 2 +ₑ minus 35) 1 47] ++
    logicDigits.map (·.absent 1)

def shiftNil : Member where
  air := 225
  mult := 153
  selector := 2
  bus := 99
  message := [c 5, c 23, c 17, c 20, c 14, k 0]
  zeros := []
  reads := []
  splits := [natural 2 20, strict (k 23 +ₑ minus 20) 2 32]

def before : Comparison := ⟨62, (k (-1) +ₑ minus 35) +ₑ c 38, c 35 +ₑ minus 38⟩
def previous : Comparison := ⟨76, (k (-1) +ₑ c 35) +ₑ minus 38, minus 35 +ₑ c 38⟩

def shiftOut : DigitSite := ⟨44, 32, 55, c 35, c 35 +ₑ minus 46, k 1, none⟩
def leftA : DigitSite :=
  ⟨5, 26, 69, c 35 +ₑ minus 38, (minus 7 +ₑ c 35) +ₑ minus 38, inv 68, some 156⟩
def leftB : DigitSite :=
  ⟨5, 29, 83, (k (-1) +ₑ c 35) +ₑ minus 38,
    ((k (-1) +ₑ minus 7) +ₑ c 35) +ₑ minus 38, c 82, some 157⟩
def rightA : DigitSite :=
  ⟨5, 26, 64, c 35 +ₑ c 38, (minus 7 +ₑ c 35) +ₑ c 38, k 1, none⟩
def rightB : DigitSite :=
  ⟨5, 29, 71, (k 1 +ₑ c 35) +ₑ c 38, ((k 1 +ₑ minus 7) +ₑ c 35) +ₑ c 38, k 1, none⟩

def rightIndexGap : Swirl.Expr := ((k (-1) +ₑ c 7) +ₑ minus 35) +ₑ minus 38

/-- One tested bit per shift amount. Each occurrence of the scale is
expanded by the exporter as a sum with weights in ascending index order. -/
def shiftTest (i : Nat) : Swirl.Expr :=
  if i = 0 then c 41 else k (-ofNat i) +ₑ c 41

def shiftWeight (complement : Bool) (i : Nat) : F :=
  ofNat (2 ^ (if complement then 24 - i else i))

def shiftTerm (start : Nat) (complement : Bool) (i : Nat) : Swirl.Expr :=
  if !complement && i == 0 then c start
  else c (start + 2 * i) *ₑ k (shiftWeight complement i)

def shiftScale (start : Nat) (complement : Bool) : Nat → Swirl.Expr
  | 0 => shiftTerm start complement 0
  | n + 1 => shiftScale start complement n +ₑ shiftTerm start complement (n + 1)

def scaleAfter (head : Swirl.Expr) (start : Nat) (complement : Bool) : Nat → Swirl.Expr
  | 0 => head +ₑ shiftTerm start complement 0
  | n + 1 => scaleAfter head start complement n +ₑ shiftTerm start complement (n + 1)

def carryCols (right : Bool) : Nat × Nat × Nat :=
  if right then (130, 135, 136) else (142, 147, 148)

def shiftEquations (right : Bool) : List Swirl.Expr :=
  let sel := if right then 4 else 3
  let start := if right then 78 else 90
  let (a, b, out) := carryCols right
  let part := shiftScale start (!right) 23
  let other := shiftScale start right 23
  (List.range 24).flatMap (fun i => tagTests sel (shiftTest i) (start + 2 * i) (start + 2 * i + 1)) ++
  [on sel (part *ₑ c 14 -ₑ c a), eq sel 26 (c 17 +ₑ c a),
   on sel (part *ₑ c 20 -ₑ c b), eq sel 29 (c 23 +ₑ c b),
   on sel (other *ₑ (if right then c 23 else c 17) -ₑ c out),
   eq sel 32 ((if right then c 14 else c 20) +ₑ c out)]

def shiftPartSplits (right : Bool) : List Split :=
  let sel := if right then 4 else 3
  let start := if right then 78 else 90
  let lo := if right then 126 else 138
  [strict (scaleAfter (k (-1) +ₑ minus 17) start (!right) 23) sel lo,
   strict (scaleAfter (k (-1) +ₑ minus 14) start right 23) sel (lo + 2),
   strict (scaleAfter (k (-1) +ₑ minus 23) start (!right) 23) sel (lo + 5),
   strict (scaleAfter (k (-1) +ₑ minus 20) start right 23) sel (lo + 7)]

def shiftStep (right : Bool) : Member :=
  let sel := if right then 4 else 3
  let dir := k (if right then 1 else 0)
  let digits := if right then [shiftOut, rightA, rightB] else [shiftOut, leftA, leftB]
  { air := 225
    mult := if right then 155 else 154
    selector := sel
    bus := 99
    message := [c 5, c 44, c 38, c 41, dir, k 1 +ₑ c 35]
    zeros := [eq sel 6 (k 9), eq sel 45 (k 9)] ++
      digits.flatMap (·.zeros sel) ++ shiftEquations right ++
      (if right then [] else before.zeros sel ++ previous.zeros sel ++
        [eq sel 62 (c 68), on sel (c 68) *ₑ c 26,
         eq sel 76 (c 82), on sel (inv 82) *ₑ c 29])
    reads := [record sel 3 5 9, record sel 3 44 9, need sel 99 [c 5, c 44, c 38, c 41, dir, c 35]] ++
      digits.map (·.request sel)
    splits := [natural sel 14, natural sel 17, natural sel 20, natural sel 23, natural sel 35, natural sel 38, natural sel 41, strict (k 23 +ₑ minus 41) sel 53] ++
      digits.map (·.absent sel) ++ shiftPartSplits right ++
      (if right then [strict rightIndexGap sel 62] else before.splits sel ++ previous.splits sel) }

def checkLayout (key : OracleCircuit) : Bool :=
  Normal.checkBus key 98 [logicNil, logicStep] &&
  Normal.checkBus key 99 [shiftNil, shiftStep false, shiftStep true]

end VLean.K.Judgment.NatLogic
