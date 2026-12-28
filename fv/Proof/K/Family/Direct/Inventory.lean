import Proof.K.Judgment.Normal.Inventory
import Proof.K.GroupedExport.Inventory

/-! The two admission rules of AIR 213 for one nonempty inductive type
without parameters and indices, and the two rules that check an equation of
its recursor. Column 1 selects `adm-direct`, whose sort is positive, and
column 2 selects `adm-direct-prop`, whose sort is zero. Their rows have the
same fields. The second has two more columns for the test on the number of
constructors, and one more for the K flag, so one description serves both.

The lists name the polynomials, requests and range checks that the
admission proof uses, in the form in which they occur in the exported AIR.

Rust: `crates/vlean-circuit/src/rule/inductive.rs`, `Rule::direct_admission`,
`Rule::recursor_check` and `Rule::direct_rule_check`. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record childDifference previous tagTests)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The two admission rules: the sort is positive, or it is `Prop`. -/
inductive Kind where
  | positive
  | prop
  deriving DecidableEq

namespace Kind

def selector : Kind → Nat
  | positive => 1
  | prop => 2

/-- The displacement of the columns from the former's type record on. -/
def early : Kind → Nat
  | positive => 0
  | prop => 2

/-- The displacement of the columns after the flag of the loop. -/
def late : Kind → Nat
  | positive => 0
  | prop => 3

/-- The multiplicity column of the first publication. -/
def firstMult : Kind → Nat
  | positive => 444
  | prop => 460

/-- Whether the recursor eliminates into every sort. A proposition does so
when it has one constructor, which column 104 tests. -/
def largeFlag : Kind → Swirl.Expr
  | positive => k 1
  | prop => c 104

/-- The flag that switches off the field form in the loop. -/
def propFlag : Kind → Swirl.Expr
  | positive => k 0
  | prop => k 1

def kFlag : Kind → Swirl.Expr
  | positive => k 0
  | prop => c 207

/-- The recursor's universe count. -/
def arity : Kind → Swirl.Expr
  | positive => k 1 +ₑ c 10
  | prop => c 10 +ₑ c 104

/-- The request that decides the former's sort. -/
def sortTest : Kind → Interaction
  | positive => need 1 17 [c 105]
  | prop => need 2 16 [c 107]

/-- The constraints that only one of the rules has: the test for a single
constructor and the K flag of a proposition. -/
def ownZeros : Kind → List Swirl.Expr
  | positive => []
  | prop => tagTests 2 (k (-1) +ₑ c 36) 104 105 ++
      [on 2 (c 104 *ₑ (k 1 +ₑ c 206 *ₑ k (-1)) -ₑ c 207)]

end Kind

/-- A stored record whose identifier is at `id` and whose fields start at `start`. -/
def pinned (sel bus id start width : Nat) : Interaction :=
  need sel bus (c id :: (List.range' start width).map c)

/-- One compression whose left state is the setup digest at `slot`. The setup
stores each limb next to its negation. -/
def setupStep (count : Swirl.Expr) (slot : Nat) (right : List Swirl.Expr) (out : Nat) :
    Interaction :=
  ⟨2, ((List.range 8).map fun i => .param (16 * slot + 2 * i)) ++ right ++
    (List.range 8).map fun i => .param (16 * slot + (2 * i + 1)) +ₑ c (out + i), count, 1⟩

def cols (start : Nat) : List Swirl.Expr := (List.range 8).map fun i => c (start + i)

/-- The payload of an address: the committed interface at `state`, corrected
by the eight columns at `shift`. -/
def shifted (state shift : Nat) : List Swirl.Expr :=
  (List.range 8).map fun i => c (state + i) +ₑ c (shift + i)

/-- The request that ends the constructor loop. -/
def loopEnd (t : Kind) : List Swirl.Expr :=
  [c 8, c 48, c 32, c 42, c 72, c (121 + t.early), t.propFlag, t.kFlag, c 32, c 90,
    c (171 + t.early), c (204 + t.early)] ++ cols (205 + t.late) ++ cols (213 + t.late)

/-- An admission rule at the stage provider of the former, which carries the
admission rank 97.

Fields: former slot 8, constructor array 32, first rank 39, level array 42 of
the former's parameters, recursor slot 48, recursor constant 72, sort of the
recursor's type 81, rule array 90, last rank 97. The remaining columns are
displaced by `early` up to 204 and by `late` after it. Records of the types:
the former's sort 104, the recursor's type 112, its motive 120, the major
128 with its level array 136, the motive's sort 141 with its level 149, the
result 171 with its body 180 and the two variables 188 and 196. The checking
rank is 163, the flag of the loop 204. -/
def rule (t : Kind) : Member where
  air := 213
  selector := t.selector
  mult := t.firstMult
  bus := 130
  message := [c 32, c 8, c 39, c 97]
  zeros := [
    -- the two slots and the constant of the recursor
    eq t.selector 9 (k 4), eq t.selector 49 (k 6), eq t.selector 50 t.arity,
    on t.selector (c 13), on t.selector (c 53), eq t.selector 15 (c 97), eq t.selector 55 (c 97),
    eq t.selector 73 (k 3), eq t.selector 74 (c 48), eq t.selector 46 (c 10),
    eq t.selector (169 + t.early) (c 50), eq t.selector 36 (c 94),
    -- the former is a sort, and the recursor's type has a sort
    eq t.selector (104 + t.early) (k 2), eq t.selector 82 (k 2),
    -- the motive
    eq t.selector (112 + t.early) (k 6), eq t.selector (120 + t.early) (k 6),
    eq t.selector (128 + t.early) (k 3), eq t.selector (129 + t.early) (c 8),
    eq t.selector (139 + t.early) (c 10), eq t.selector (141 + t.early) (k 2),
    eq t.selector (149 + t.early) t.largeFlag, on t.selector (c (150 + t.early)),
    -- the result
    eq t.selector (172 + t.early) (k 6), eq t.selector (173 + t.early) (c (121 + t.early)),
    eq t.selector (180 + t.early) (k 4), on t.selector (c (188 + t.early)),
    eq t.selector (189 + t.early) (k 1 +ₑ c 36),
    on t.selector (c (196 + t.early)), on t.selector (c (197 + t.early)),
    -- the flags
    on t.selector (c (204 + t.early) *ₑ (k (-1) +ₑ c (204 + t.early))),
    on t.selector (t.kFlag -ₑ c (271 + t.late)),
    (c t.selector *ₑ (k 1 +ₑ c (271 + t.late) *ₑ k (-1))) *ₑ c (t.firstMult + 4)] ++
    t.ownZeros ++
    (List.range 8).map (fun i => eq t.selector (56 + i) (c (155 + t.early + i))) ++
    (List.range 8).map (fun i => eq t.selector (326 + t.late + i) (c (24 + i))) ++
    (List.range 8).map (fun i => eq t.selector (394 + t.late + i) (c (64 + i)))
  reads := [record t.selector 7 8 24, record t.selector 5 32 7, record t.selector 6 42 6,
    record t.selector 7 48 24, record t.selector 3 72 9, record t.selector 3 81 9,
    record t.selector 5 90 7, need t.selector 59 [k 1, c 32, c 39, c 97],
    need t.selector 127 [c 8, k 0], need t.selector 127 [c 48, k 0],
    pinned t.selector 3 11 (104 + t.early) 8, pinned t.selector 3 51 (112 + t.early) 8,
    pinned t.selector 3 (113 + t.early) (120 + t.early) 8,
    pinned t.selector 3 (121 + t.early) (128 + t.early) 8,
    pinned t.selector 6 (130 + t.early) (136 + t.early) 5,
    need t.selector 48 [c (130 + t.early), t.largeFlag],
    pinned t.selector 3 (122 + t.early) (141 + t.early) 8,
    pinned t.selector 4 (142 + t.early) (149 + t.early) 6,
    need t.selector 18 [c 51, c 81, c (163 + t.early)], t.sortTest,
    need t.selector 48 [c 42, k 0], pinned t.selector 6 75 (166 + t.early) 5,
    need t.selector 48 [c 75, k 0], record t.selector 3 (171 + t.early) 9,
    pinned t.selector 3 (174 + t.early) (180 + t.early) 8,
    pinned t.selector 3 (181 + t.early) (188 + t.early) 8,
    pinned t.selector 3 (182 + t.early) (196 + t.early) 8,
    need t.selector 51 (loopEnd t),
    setupStep (c t.selector) 12 (cols 16) (155 + t.early),
    setupStep (c t.selector) 14 (shifted (310 + t.late) (318 + t.late)) (326 + t.late),
    setupStep (c t.selector) 15 (shifted (378 + t.late) (386 + t.late)) (394 + t.late)]
  splits := [⟨c t.selector, c 39, 40, 41⟩, natural t.selector 97,
    ⟨c t.selector, previous 97, 100, 101⟩, ⟨c t.selector, previous 36, 102, 103⟩,
    ⟨c t.selector, childDifference 97 (163 + t.early), 164 + t.early, 165 + t.early⟩]

/-- The records that an admission row provides, and the columns of their
multiplicities: stages, package data, RecK, the declaration ledger,
addresses, the two exports, admission ranks, constant types, and the block
root that the constructor steps read. -/
def publications (t : Kind) : List (Interaction × Nat) :=
  [⟨130, [c 32, c 8, c 39, c 97]⟩, ⟨130, [c 32, c 48, c 39, c 97]⟩,
    ⟨84, [c 8, k 0, k 0, c 36, c (204 + t.early), c 97]⟩,
    ⟨81, [c 48, k 1 +ₑ c 36, k 0, c 97]⟩, ⟨83, [c 48, k 0, c 97]⟩,
    ⟨132, [c 97, c 8, k 0, k 0, k 0]⟩, ⟨28, c 8 :: cols (326 + t.late)⟩,
    ⟨45, c 8 :: cols (350 + t.late)⟩, ⟨26, [c 8, c 97]⟩, ⟨24, [c 8, c 10, c 11, c 97]⟩,
    ⟨132, [c 97, c 48, k 2, k 0, k 0]⟩, ⟨28, c 48 :: cols (394 + t.late)⟩,
    ⟨45, c 48 :: cols (418 + t.late)⟩, ⟨26, [c 48, c 97]⟩, ⟨24, [c 48, c 50, c 51, c 97]⟩,
    ⟨52, [c 8, c 48, c 32, c 42, c 72, c (121 + t.early), t.propFlag, c 97, c 39] ++
      cols (238 + t.late)⟩].zipIdx.map
    fun ((bus, message), i) =>
      (⟨bus, message, .neg (c (t.firstMult + i)), 0⟩, t.firstMult + i)

/-- Every publication is present and is switched off when the rule is not selected. -/
def publishes (t : Kind) (a : Air) : Bool :=
  (publications t).all fun (it, mult) => a.interactions.contains it &&
    a.zeros.contains ((k 1 -ₑ c t.selector) *ₑ c mult)

def matchesAir (a : Air) : Bool :=
  [Kind.positive, .prop].all fun t => (rule t).matches a && publishes t a

def checkRows (key : OracleCircuit) : Bool :=
  key.circuit.airs.any (·.id == 213) &&
  key.circuit.airs.all fun a => a.id != 213 || matchesAir a

/-- `recursor-direct-rule`, the provider of `DirectRuleCheck` (151). It opens
the right-hand side at one list of local variables, which is the prefix
followed by the fields. The major premise applies the constructor to the
fields, and there are no indices.

Fields: binders 8, constructor count 15, constructor 18, fields 27, indices
34, major 41, field count 50, prefix 53, recursor 60, right-hand side 69,
opened right-hand side 78, rank 87. -/
def directRule : Member where
  air := 213
  selector := 7
  mult := 483
  bus := 151
  message := [c 60, c 18, c 69, c 15, c 50, c 87]
  zeros := [on 7 (c 35), eq 7 57 (k 1 +ₑ c 15), eq 7 31 (c 50)]
  reads := [record 7 5 27 7, record 7 5 34 7, record 7 5 53 7, need 7 60 [c 53, c 27, c 8],
    need 7 64 [c 8, k 0], need 7 63 [c 78, c 8, c 69], need 7 61 [c 18, c 27, c 41],
    need 7 150 [c 60, c 53, c 34, c 41, c 8, c 69, c 87]]
  splits := [natural 7 15, natural 7 50, natural 7 87, ⟨c 7, previous 87, 90, 91⟩]

/-- `recursor-rule`, the provider of `RecursorRuleCheck` (150). The recursor
applied to the prefix, the indices and the major premise has the type of the
reduct, up to conversion.

Fields: actual type 8, application to the indices 17, binders 26, expected
type 33, indices 42, left-hand side 49, major 58, prefix 67, recursor 74,
application to the prefix 83, reduct 92, reversed binders 101, right-hand
side 108, shifted right-hand side 117, tail 126, rank 135. -/
def equationRule : Member where
  air := 213
  selector := 6
  mult := 482
  bus := 150
  message := [c 74, c 67, c 42, c 58, c 26, c 108, c 135]
  zeros := [eq 6 75 (k 3), eq 6 50 (k 4), eq 6 51 (c 17), eq 6 52 (c 58)] ++
    tagTests 6 (c 8 +ₑ c 33 *ₑ k (-1)) 146 147 ++
    [on 6 ((k 1 +ₑ c 146 *ₑ k (-1)) -ₑ c 148)]
  reads := [record 6 5 26 7, record 6 3 49 9, record 6 3 74 9, need 6 61 [c 74, c 67, c 83],
    need 6 61 [c 83, c 42, c 17], need 6 109 [c 108, c 77, c 117], need 6 106 [c 117, c 30, c 126],
    need 6 108 [c 26, c 101], need 6 10 [c 126, c 101, k 0, c 92], need 6 19 [c 49, c 33, c 140],
    need 6 19 [c 92, c 8, c 143], ⟨21, [c 8, c 33, k 0, c 149], c 6 *ₑ c 148, 1⟩]
  splits := [natural 6 135, ⟨c 6, previous 135, 138, 139⟩,
    ⟨c 6, childDifference 135 140, 141, 142⟩, ⟨c 6, childDifference 135 143, 144, 145⟩,
    ⟨c 6 *ₑ c 148, childDifference 135 149, 150, 151⟩]

/-- Bus 151 has one provider and bus 150 has one provider. Every other
interaction on them is a request. -/
def checkEquations (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 151 [directRule] && Judgment.Normal.checkBus key 150 [equationRule]

def checkInventory (key : OracleCircuit) : Bool := checkRows key && checkEquations key

end VLean.K.Family.Direct
