import Proof.K.Judgment.Rule
import Proof.K.Expressions.Arithmetic

/-! The three standalone iota rows of the exported K circuit: `red-iota`
(AIR 166), `red-iota-succ` (AIR 167) and `red-iota-k` (AIR 168), from
`Rule::iota`, `Rule::iota_k` and `Rule::successor_major` in vlean-circuit.

The rows share the recursor spine, the constructor spine and the firing
of the authenticated rule. `Cols` names the first column of each shared
record. The requirements are the exported polynomials and interactions,
checked below against `Generated.candidateCircuit`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The first column of each record that every iota row carries. Arrays
have seven columns, expressions nine, slots twenty-four and the level
array six. A digest occupies eight columns. -/
structure Cols where
  air : Nat
  args : Nat
  before : Nat
  ctorArgs : Nat
  ctorHead : Nat
  ctorPrefix : Nat
  subject : Nat
  out : Nat
  fieldApp : Nat
  fields : Nat
  head : Nat
  indices : Nat
  item : Nat
  ctor : Nat
  major : Nat
  reduced : Nat
  pre : Nat
  prefixApp : Nat
  recursor : Nat
  recTail : Nat
  rhs : Nat
  shifted : Nat
  tail : Nat
  through : Nat
  us : Nat
  rank : Nat
  recRank : Nat
  ctorRank : Nat
  typeRank : Nat
  address : Nat
  lpb : Nat
  hash : Nat
  first : Nat
  second : Nat
  digest : Nat
  mult : Nat
  register : Nat

def array (start : Nat) : Requirement := .request 5 (List.range' start 7) (c 0)
def slot (start : Nat) : Requirement := .request 7 (List.range' start 24) (c 0)
def levels (start : Nat) : Requirement := .request 6 (List.range' start 6) (c 0)

/-- The recursor application: its constant head, the slot of a recursor
with the supplied universe arity, and the split of the arguments into the
prefix, the indices, the major premise and the remaining arguments. -/
def Cols.spine (m : Cols) : List Requirement := [
  array m.args, array m.before, array m.indices, array m.pre, array m.tail, array m.through,
  Rule.record m.head, Rule.record m.major, slot m.recursor, levels m.us,
  equalWhen 0 (m.head+1) (k 3), equalWhen 0 (m.head+2) (c m.recursor),
  equalWhen 0 (m.head+3) (c m.us), equalWhen 0 (m.recursor+1) (k 6),
  equalWhen 0 (m.us+4) (c (m.recursor+2)),
  .request 15 [m.subject, m.head, m.args] (c 0),
  .request 81 [m.recursor, m.pre+4, m.indices+4, m.recRank] (c 0),
  .request 60 [m.pre, m.indices, m.before] (c 0),
  equalWhen 0 (m.through+1) (k 1), equalWhen 0 (m.through+2) (c m.before),
  equalWhen 0 (m.through+3) (c m.major),
  .request 60 [m.through, m.tail, m.args] (c 0)]

/-- The constructor application reached by the major premise, the
constructor's field count, and the recursor type with binders through
the major premise at the rank of the recursor data. -/
def Cols.constructor (m : Cols) : List Requirement := [
  array m.ctorArgs, array m.ctorPrefix, array m.fields,
  Rule.record m.ctorHead, Rule.record m.reduced, Rule.record m.recTail, slot m.ctor,
  equalWhen 0 (m.ctorHead+1) (k 3), equalWhen 0 (m.ctorHead+2) (c m.ctor),
  equalWhen 0 (m.ctor+1) (k 5),
  .request 85 [m.ctor, m.ctorPrefix+4, m.fields+4, m.ctorRank] (c 0),
  .request 24 [m.recursor, m.recursor+2, m.recursor+3, m.typeRank] (c 0),
  Rule.smaller m.rank m.typeRank,
  equalWhen 0 m.typeRank (c m.recRank),
  .request 105 [m.recursor+3, m.through+4, m.recTail] (c 0),
  .request 15 [m.reduced, m.ctorHead, m.ctorArgs] (c 0),
  .request 60 [m.ctorPrefix, m.fields, m.ctorArgs] (c 0)]

/-- The authenticated rule and its application to the prefix, the
constructor fields and the remaining arguments. -/
def Cols.firing (m : Cols) : List Requirement := [
  Rule.record m.rhs, Rule.record m.shifted, Rule.record m.prefixApp, Rule.record m.fieldApp,
  equalWhen 0 (m.rhs+5) (k 0), equalWhen 0 (m.rhs+6) (k 0),
  .split (c 0) (c (m.recursor+2) +ₑ c (m.rhs+7) *ₑ k (-1)) m.lpb (m.lpb+1),
  .request 28 (m.ctor :: List.range' m.address 8) (c 0),
  .request 29 (m.rhs :: List.range' m.hash 8) (c 0),
  .request 82 (m.recursor :: m.item :: List.range' m.digest 8) (c 0),
  .request 109 [m.rhs, m.us, m.shifted] (c 0),
  .request 61 [m.shifted, m.pre, m.prefixApp] (c 0),
  .request 61 [m.prefixApp, m.fields, m.fieldApp] (c 0),
  .request 61 [m.fieldApp, m.tail, m.out] (c 0)]

def Cols.common (m : Cols) : List Requirement := m.spine ++ m.constructor ++ m.firing

def digestCols (start : Nat) : List Swirl.Expr := (List.range' start 8).map c

/-- The third block of a compression request is the output minus the left input. -/
def raw (out left : Nat) : List Swirl.Expr :=
  (List.range 8).map fun i => c (out+i) +ₑ c (left+i) *ₑ k (-1)

def publicSlot (id : Nat) : Interaction := ⟨127, [c id, k 0], c 0, 1⟩
def publicExpr (id : Nat) : Interaction := ⟨128, [c id, k 0], c 0, 1⟩

/-- The header block of the recursor rule item: tag 71 and the field count. -/
def Cols.header (m : Cols) : Interaction :=
  ⟨2, List.replicate 8 (k 0) ++ (k 71 :: c (m.fields+4) :: List.replicate 6 (k 0)) ++
    digestCols m.first, c 0, 1⟩

def Cols.withAddress (m : Cols) : Interaction :=
  ⟨2, digestCols m.first ++ digestCols m.address ++ raw m.second m.first, c 0, 1⟩

def Cols.withHash (m : Cols) : Interaction :=
  ⟨2, digestCols m.second ++ digestCols m.hash ++ raw m.digest m.second, c 0, 1⟩

/-- Interactions whose messages contain literals or sums. -/
def Cols.exact (m : Cols) : List Interaction :=
  [publicSlot m.recursor, publicSlot m.ctor, publicExpr m.rhs, m.header, m.withAddress, m.withHash]

/-- An optional ranked premise: the indicator of equal operands, its
inverse witness, and the gate of the request. -/
structure Optional where
  left : Nat
  right : Nat
  bit : Nat
  gate : Nat
  rank : Nat
  deriving DecidableEq

def Optional.difference (s : Optional) : Swirl.Expr := c s.left +ₑ c s.right *ₑ k (-1)

def Optional.tests (s : Optional) : List Requirement :=
  zeroTest (c 0) s.difference s.bit (s.bit+1) ++
  [.zero (c 0 *ₑ (k 1 +ₑ c s.bit *ₑ k (-1)) -ₑ c s.gate)]

def Optional.split (s : Optional) (parent : Nat) : Requirement :=
  .split (c s.gate) (Rule.gap parent s.rank) (s.rank+1) (s.rank+2)

def Optional.red (s : Optional) (parent : Nat) : List Requirement :=
  s.tests ++ [s.split parent, .request 20 [s.left, s.right, s.rank] (c s.gate)]

/-- The firing case of `red-iota` and `red-iota-succ`: a positive former
or a certificate of the constructor spine, selected by a Boolean column. -/
structure Choice where
  flag : Nat
  family : Nat
  ordinal : Nat
  positive : Nat
  rank : Nat
  deriving DecidableEq

def Choice.checked (s : Choice) : Nat := s.positive + 1

def Cols.choice (m : Cols) (s : Choice) : List Requirement := [
  slot s.family,
  .request 86 [m.ctor, s.family, s.ordinal] (c 0),
  .zero (c 0 *ₑ (c s.flag *ₑ (k (-1) +ₑ c s.flag))),
  .zero (c 0 *ₑ (k 1 +ₑ c s.flag *ₑ k (-1)) -ₑ c s.positive),
  .zero (c 0 *ₑ c s.flag -ₑ c s.checked),
  .split (c s.positive) (Rule.gap m.rank s.rank) (s.rank+1) (s.rank+2),
  .request 157 [s.family, s.rank] (c s.positive),
  .split (c s.checked) (Rule.gap m.rank s.rank) (s.rank+3) (s.rank+4),
  .request 160 [m.recursor, m.us, m.before, m.ctor, s.family, m.ctorHead+3, m.ctorPrefix,
    m.ctorArgs, m.indices, m.ctorRank, s.rank] (c s.checked)]

def Cols.layout (m : Cols) (extra : List Requirement) (inst : List Interaction := []) : Rule.Layout where
  air := m.air
  left := m.subject
  right := m.out
  rank := m.rank
  reads := m.common ++ extra
  inst := m.exact ++ inst

def Cols.route (m : Cols) : Route :=
  ⟨m.air, m.register, 20, [c m.subject, c m.out, c m.rank], m.mult, .standalone 0⟩

def Cols.matches (m : Cols) (l : Rule.Layout) (key : OracleCircuit) : Bool :=
  l.matches key && (key.circuit.airs[m.air]?).any fun a =>
    decide (a.interactions[m.register]? = some m.route.provider)

/-! ### AIR 166, `red-iota` -/

def ordinaryCols : Cols where
  air := 166
  args := 1
  before := 8
  ctorArgs := 18
  ctorHead := 25
  ctorPrefix := 34
  subject := 41
  out := 50
  fieldApp := 83
  fields := 92
  head := 99
  indices := 108
  item := 115
  ctor := 118
  major := 142
  reduced := 151
  pre := 163
  prefixApp := 170
  recursor := 179
  recTail := 203
  rhs := 212
  shifted := 221
  tail := 230
  through := 237
  us := 244
  rank := 250
  recRank := 255
  ctorRank := 269
  typeRank := 272
  address := 282
  lpb := 290
  hash := 292
  first := 300
  second := 308
  digest := 316
  mult := 324
  register := 75

def ordinaryRed : Optional := ⟨142, 151, 258, 260, 261⟩
def ordinaryChoice : Choice := ⟨15, 59, 160, 275, 277⟩

/-- A successor constructor requires a literal major premise. -/
def ordinarySucc : List Requirement :=
  zeroTest (c 0) (k (-15) +ₑ c 264) 266 267 ++
  [.zero (c 0 *ₑ c 266 -ₑ c 268), equalWhen 268 143 (k 9), .request 147 [118, 264, 265] (c 0)]

def ordinary : Rule.Layout :=
  ordinaryCols.layout (ordinaryRed.red 250 ++ ordinaryCols.choice ordinaryChoice ++ ordinarySucc)

/-! ### AIR 167, `red-iota-succ` -/

def succCols : Cols where
  air := 167
  args := 1
  before := 8
  ctorArgs := 18
  ctorHead := 25
  ctorPrefix := 34
  subject := 41
  out := 50
  fieldApp := 83
  fields := 92
  head := 99
  indices := 108
  item := 115
  ctor := 118
  major := 142
  reduced := 151
  pre := 172
  prefixApp := 179
  recursor := 188
  recTail := 212
  rhs := 221
  shifted := 230
  tail := 239
  through := 246
  us := 253
  rank := 259
  recRank := 264
  ctorRank := 278
  typeRank := 281
  address := 291
  lpb := 299
  hash := 301
  first := 309
  second := 317
  digest := 325
  mult := 333
  register := 79

def succRed : Optional := ⟨142, 151, 267, 269, 270⟩
def succChoice : Choice := ⟨15, 59, 169, 284, 286⟩

/-- The constructor is the successor and the reduced major premise has
`NatSafe` evidence at a smaller rank. -/
def succSafe : List Requirement := [
  Rule.record 160,
  .request 147 [118, 273, 274] (c 0), equalWhen 0 273 (k 15),
  .request 149 [151, 160, 275] (c 0), Rule.smaller 259 275]

def successor : Rule.Layout :=
  succCols.layout (succRed.red 259 ++ succCols.choice succChoice ++ succSafe)

/-! ### AIR 168, `red-iota-k` -/

def kCols : Cols where
  air := 168
  args := 1
  before := 8
  ctorArgs := 15
  ctorHead := 22
  ctorPrefix := 31
  subject := 38
  out := 47
  fieldApp := 112
  fields := 121
  head := 128
  indices := 137
  item := 144
  ctor := 147
  major := 171
  reduced := 187
  pre := 223
  prefixApp := 230
  recursor := 239
  recTail := 263
  rhs := 272
  shifted := 281
  tail := 290
  through := 297
  us := 304
  rank := 310
  recRank := 315
  ctorRank := 318
  typeRank := 321
  address := 333
  lpb := 359
  hash := 361
  first := 369
  second := 377
  digest := 385
  mult := 393
  register := 89

/-- The sort of the major premise's type, after an optional reduction. -/
def kSortRed : Optional := ⟨205, 196, 327, 329, 330⟩
/-- The major premise's type, reduced to the family application. -/
def kTypeRed : Optional := ⟨214, 56, 347, 349, 350⟩
/-- The major premise against the constructor application, in strict mode. -/
def kEq : Optional := ⟨171, 187, 353, 355, 356⟩

def kDefEq : Interaction := ⟨21, [c 171, c 187, k 1, c 356], c 355, 1⟩
def kCtorOf : Interaction := ⟨86, [c 147, c 88, k 0], c 0, 1⟩

def kExtra : List Requirement :=
  [Rule.record 56, array 65, Rule.record 72, array 81, slot 88,
   .request 4 (List.range' 180 7) (c 0), Rule.record 196, Rule.record 205, Rule.record 214,
   -- the major premise's type is a proposition
   .request 19 [214, 205, 324] (c 0), Rule.smaller 310 324] ++
  kSortRed.red 310 ++
  [equalWhen 0 197 (k 2), equalWhen 0 198 (c 180), equalWhen 0 185 (k 1),
   -- the recursor supports K at the rank of its data, and the rule is its first
   .request 83 [239, 19, 341] (c 0), equalWhen 0 341 (c 315), equalWhen 0 144 (k 0),
   .request 19 [171, 214, 344] (c 0), Rule.smaller 310 344] ++
  kTypeRed.red 310 ++ kEq.tests ++
  [kEq.split 310,
   -- the family of the major premise's type
   equalWhen 0 73 (k 3), equalWhen 0 74 (c 88), equalWhen 0 75 (c 25), equalWhen 0 89 (k 4),
   .request 15 [56, 72, 65] (c 0), .request 60 [15, 81, 65] (c 0),
   equalWhen 0 85 (c 141), equalWhen 0 125 (k 0)]

def kRule : Rule.Layout := kCols.layout kExtra [kDefEq, kCtorOf]

def checkInventory (key : OracleCircuit) : Bool :=
  ordinaryCols.matches ordinary key && succCols.matches successor key && kCols.matches kRule key

#guard Generated.candidateCircuit.any (ordinaryCols.matches ordinary)
#guard Generated.candidateCircuit.any (succCols.matches successor)
#guard Generated.candidateCircuit.any (kCols.matches kRule)
#guard Generated.candidateCircuit.any checkInventory

end VLean.K.Judgment.Iota
