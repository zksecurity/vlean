import Proof.K.Judgment.Stuck.Inventory

/-! The Red and DefEq members of AIR 234, `group-evaluation-guards` in
`crates/vlean-circuit/src/groups.rs`. Members 0, 1 and 13 provide Red and
members 10, 11 and 12 provide DefEq in both modes. Members 2 to 9 are the
Stuck providers of `Proof.K.Judgment.Stuck`.

The polynomials and requests come from `Rule::delta_nat`,
`Rule::primitive_value`, `Rule::reduction_sides`, `Rule::congruence_sides`
and `Rule::delta_open` in `crates/vlean-circuit/src/rule/guard.rs`, written
as they occur in the exported AIR. Each list names only what the proofs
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

def members : List Member := [deltaNatLeft, deltaNatRight]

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
