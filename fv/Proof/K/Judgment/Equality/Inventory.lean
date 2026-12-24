import Proof.K.Judgment.Requests

/-! Static requirements on seven DefEq rule AIRs of the exported K circuit:
symmetry (171), reduction (172), application (173), binders (174 and 175) sorts (176) and constants (177).
Columns and polynomials follow `Rule::equality`, `Rule::strict`,
`Rule::premise_when`, `Rule::defeq_optional` and `Rule::defeq_conclusion`
in `crates/vlean-circuit/src/rule.rs`, with `Spec::lt`, `Spec::is_zero`
and `Spec::and` in `crates/vlean-circuit/src/air.rs`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality

open Swirl JudgmentRouting
open Point (guardedZero record)

/-- Columns shared by every DefEq rule row. Both providers carry the two
operands and the rank. The strict provider is enabled by the product of
the row gate and the strict flag. -/
structure Header where
  air : Nat
  left : Nat
  right : Nat
  strict : Nat
  strictGate : Nat
  rank : Nat
  rankLow : Nat
  rankHigh : Nat

/-- The row gate and the strict flag are bits, and `Spec::and` stores their product. -/
def Header.zeros (h : Header) : List Swirl.Expr :=
  [.mul (.cur 0) (.add (.lit (-1)) (.cur 0)),
    guardedZero 0 (.mul (.cur h.strict) (.add (.lit (-1)) (.cur h.strict))),
    .sub (.mul (.cur 0) (.cur h.strict)) (.cur h.strictGate)]

/-- A range-checked value: its two limbs are looked up under `gate`. -/
structure Split where
  gate : Swirl.Expr
  value : Swirl.Expr
  low : Nat
  high : Nat
  deriving DecidableEq

def Split.matches (s : Split) (a : Air) : Bool :=
  Range.splitMatches a s.gate s.value (.cur s.low) (.cur s.high)

/-- `rank - child - 1`, the operand that `Spec::lt` range-checks. -/
def childDiff (rank child : Nat) : Swirl.Expr :=
  .add (.add (.lit (-1)) (.cur rank)) (.mul (.cur child) (.lit (-1)))

/-- The premise of `Rule::premise_when` at rank column `child`. -/
def childSplit (gate rank child low high : Nat) : Split :=
  ⟨.cur gate, childDiff rank child, low, high⟩

/-- `Spec::is_zero` on the difference of two identifier columns, and the
gate of the request that `Rule::defeq_optional` issues when they differ.
The inverse witness is not needed here: a gate of zero forces the indicator
to one, and then the identifiers agree. -/
def optional (left right indicator gate : Nat) : List Swirl.Expr :=
  [guardedZero 0 (.mul (.add (.cur left) (.mul (.cur right) (.lit (-1)))) (.cur indicator)),
    .sub (.mul (.cur 0) (.add (.lit 1) (.mul (.cur indicator) (.lit (-1))))) (.cur gate),
    .mul (.cur gate) (.add (.lit (-1)) (.cur gate))]

/-- A column equals an expression on live rows. -/
def eq (i : Nat) (rhs : Swirl.Expr) : Swirl.Expr :=
  guardedZero 0 (.sub (.cur i) rhs)

structure Rule where
  header : Header
  zeros : List Swirl.Expr
  reads : List Interaction
  splits : List Split

/-- AIR 171. The operands are columns 1 and 10 with loose-bound fields 6
and 15. The reversed comparison is requested at rank column 28 in the
mode of the strict gate. -/
def symm : Rule where
  header := ⟨171, 1, 10, 19, 27, 22, 23, 24⟩
  zeros := [guardedZero 0 (.cur 6), guardedZero 0 (.cur 15)]
  reads := [record 3 1 9, record 3 10 9,
    ⟨21, [.cur 10, .cur 1, .cur 27, .cur 28], .cur 0, 1⟩]
  splits := [childSplit 0 22 28 29 30]

/-- AIR 172. The subject, its reduct and the other side are columns 1, 10
and 19. The reduction is requested at rank column 37. The remaining
comparison is requested under gate 42 at rank column 43, and the Shape
guard on the other side under the complementary gate. -/
def red : Rule where
  header := ⟨172, 1, 19, 28, 36, 31, 32, 33⟩
  zeros := [guardedZero 0 (.cur 6), guardedZero 0 (.cur 24)] ++ optional 10 19 40 42
  reads := [record 3 1 9, record 3 19 9,
    ⟨20, [.cur 1, .cur 10, .cur 37], .cur 0, 1⟩,
    ⟨21, [.cur 10, .cur 19, .cur 36, .cur 43], .cur 42, 1⟩,
    ⟨154, [.cur 19], .add (.cur 0) (.mul (.cur 42) (.lit (-1))), 1⟩]
  splits := [childSplit 0 31 37 38 39, childSplit 42 31 43 44 45]

/-- AIR 173. Both operands are application records over the functions in
columns 19 and 28 and the arguments in columns 40 and 49. Each pair is
compared under its own gate, and both operands have a Shape guard. -/
def app : Rule where
  header := ⟨173, 1, 10, 37, 63, 58, 59, 60⟩
  zeros := [guardedZero 0 (.cur 6), guardedZero 0 (.cur 15),
    eq 2 (.lit 4), eq 3 (.cur 19), eq 4 (.cur 40),
    eq 11 (.lit 4), eq 12 (.cur 28), eq 13 (.cur 49)] ++
    optional 19 28 64 66 ++ optional 40 49 70 72
  reads := [record 3 1 9, record 3 10 9,
    ⟨21, [.cur 19, .cur 28, .cur 63, .cur 67], .cur 66, 1⟩,
    ⟨21, [.cur 40, .cur 49, .cur 63, .cur 73], .cur 72, 1⟩,
    ⟨154, [.cur 1], .cur 0, 1⟩, ⟨154, [.cur 10], .cur 0, 1⟩]
  splits := [childSplit 66 58 67 68 69, childSplit 72 58 73 74 75]

/-- AIR 176. Both operands are sort records over the levels in columns 29
and 36, and both levels are normalized to the level in column 19. -/
def sort : Rule where
  header := ⟨176, 1, 10, 26, 48, 43, 44, 45⟩
  zeros := [guardedZero 0 (.cur 6), guardedZero 0 (.cur 15),
    eq 2 (.lit 2), eq 3 (.cur 29), eq 11 (.lit 2), eq 12 (.cur 36)]
  reads := [record 3 1 9, record 3 10 9,
    ⟨142, [.cur 29, .cur 19], .cur 0, 1⟩, ⟨142, [.cur 36, .cur 19], .cur 0, 1⟩]
  splits := []

/-- AIR 174 carries two extra type records for the body comparison.
All columns from the left binder through the body rank shift by 18. -/
def offset (lam : Bool) : Nat := if lam then 18 else 0

def slack (depth bound lo hi : Nat) : Split :=
  ⟨.cur 0, .add (.cur depth) (.mul (.cur bound) (.lit (-1))), lo, hi⟩

def binder (lam : Bool) : Rule :=
  let n := offset lam
  let tag : Swirl.Expr := .lit (if lam then 5 else 6)
  { header := ⟨if lam then 174 else 175, n+19, n+35, n+72, n+107, n+102, n+103, n+104⟩
    zeros :=
      [eq (n+20) tag, eq (n+21) (.cur 1), eq (n+22) (.cur (n+54)),
       eq (n+36) tag, eq (n+37) (.cur 10), eq (n+38) (.cur (n+75)),
       eq (n+94) (.lit 1), eq (n+95) (.cur (n+44)), eq (n+96) (.cur 1),
       guardedZero 0 (.cur (n+48)), eq (n+29) (.lit 1), eq (n+30) (.cur (n+47)),
       eq (n+31) (.cur (n+93)), guardedZero 0 (.cur (n+24)), guardedZero 0 (.cur (n+40))] ++
      optional 1 10 (n+108) (n+110) ++ optional (n+63) (n+84) (n+118) (n+120) ++
      (if lam then optional 19 28 148 150 else [])
    reads :=
      [record 3 (n+19) 9, record 3 (n+35) 9, record 3 (n+93) 9, record 5 (n+28) 7,
       record 5 (n+47) 7,
       ⟨21, [.cur 1, .cur 10, .cur (n+107), .cur (n+111)], .cur (n+110), 1⟩,
       ⟨10, [.cur (n+54), .cur (n+28), .lit 0, .cur (n+63)], .cur 0, 1⟩,
       ⟨10, [.cur (n+75), .cur (n+28), .lit 0, .cur (n+84)], .cur 0, 1⟩,
       ⟨21, [.cur (n+63), .cur (n+84), .cur (n+107), .cur (n+121)], .cur (n+120), 1⟩] ++
      (if lam then [⟨18, [.cur 81, .cur 19, .cur 142], .cur 138, 1⟩,
        ⟨18, [.cur 102, .cur 28, .cur 145], .cur 138, 1⟩,
        ⟨21, [.cur 19, .cur 28, .lit 0, .cur 151], .cur 150, 1⟩] else [])
    splits :=
      [childSplit (n+110) (n+102) (n+111) (n+112) (n+113),
       childSplit (n+120) (n+102) (n+121) (n+122) (n+123),
       slack (n+44) (n+25) (n+114) (n+115), slack (n+44) (n+41) (n+116) (n+117)] ++
      (if lam then [childSplit 138 120 142 143 144, childSplit 138 120 145 146 147,
        childSplit 150 120 151 152 153] else []) }

/-- For definition and theorem slots the arrays must be identical.
The zero indicators for slot kinds one and two enforce this condition. -/
def constant : Rule where
  header := ⟨177, 1, 10, 43, 63, 58, 59, 60⟩
  zeros :=
    [eq 2 (.lit 3), eq 3 (.cur 19), eq 4 (.cur 46),
     eq 11 (.lit 3), eq 12 (.cur 19), eq 13 (.cur 52),
     guardedZero 0 (.cur 6), guardedZero 0 (.cur 15),
     guardedZero 0 (.mul (.add (.cur 46) (.mul (.cur 52) (.lit (-1)))) (.cur 64)),
     guardedZero 0 (.sub (.mul (.add (.lit (-1)) (.cur 20)) (.cur 67))
       (.add (.lit 1) (.mul (.cur 66) (.lit (-1))))),
     guardedZero 0 (.mul (.cur 66) (.add (.lit 1) (.mul (.cur 64) (.lit (-1))))),
     guardedZero 0 (.sub (.mul (.add (.lit (-2)) (.cur 20)) (.cur 69))
       (.add (.lit 1) (.mul (.cur 68) (.lit (-1))))),
     guardedZero 0 (.mul (.cur 68) (.add (.lit 1) (.mul (.cur 64) (.lit (-1)))))]
  reads := [record 3 1 9, record 3 10 9, record 7 19 24,
    ⟨23, [.cur 46, .cur 52, .cur 70], .cur 0, 1⟩]
  splits := []

def rules : List Rule := [symm, red, app, sort, binder true, binder false, constant]

def Rule.matches (rule : Rule) (a : Air) : Bool :=
  a.id == rule.header.air &&
  (rule.header.zeros ++ rule.zeros).all a.zeros.contains &&
  rule.reads.all (fun it => decide (it ∈ a.interactions)) &&
  Range.splitMatches a (.cur 0) (.cur rule.header.rank)
    (.cur rule.header.rankLow) (.cur rule.header.rankHigh) &&
  rule.splits.all (·.matches a)

/-- Each rule AIR is present at its index with the header polynomials, its
own polynomials and requests, the split of its rank and the split of
every premise difference. -/
def checkEquality (key : OracleCircuit) : Bool :=
  rules.all fun rule =>
    match key.circuit.airs[rule.header.air]? with
    | none => false
    | some a => rule.matches a

/- Controls on the same fixture. The check fails once AIR 171 loses the
product of the gate and the strict flag, a loose-bound constraint, its
premise request or the high limb of the premise difference, once AIR 172
loses the bit constraint of its optional gate or its Shape guard, once
AIR 173 loses a constructor tag or an argument link, once AIR 176 loses a
level link or a normalization request, and once an AIR is moved. -/
def checkMutations (key : OracleCircuit) : Bool :=
  let edit (id : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with
        airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }
  let dropZero (id : Nat) (e : Swirl.Expr) : OracleCircuit :=
    edit id fun a => { a with zeros := a.zeros.erase e }
  let dropRead (id : Nat) (it : Interaction) : OracleCircuit :=
    edit id fun a => { a with interactions := a.interactions.erase it }
  !checkEquality (dropZero 171 (.sub (.mul (.cur 0) (.cur 19)) (.cur 27))) &&
  !checkEquality (dropZero 171 (guardedZero 0 (.cur 15))) &&
  !checkEquality (dropRead 171 ⟨21, [.cur 10, .cur 1, .cur 27, .cur 28], .cur 0, 1⟩) &&
  !checkEquality (dropRead 171 ⟨124, [.cur 30], .cur 0, 1⟩) &&
  !checkEquality (dropZero 172 (.mul (.cur 42) (.add (.lit (-1)) (.cur 42)))) &&
  !checkEquality (dropRead 172
    ⟨154, [.cur 19], .add (.cur 0) (.mul (.cur 42) (.lit (-1))), 1⟩) &&
  !checkEquality (dropZero 173 (eq 11 (.lit 4))) &&
  !checkEquality (dropZero 173 (eq 4 (.cur 40))) &&
  !checkEquality (dropZero 176 (eq 12 (.cur 36))) &&
  !checkEquality (dropRead 176 ⟨142, [.cur 29, .cur 19], .cur 0, 1⟩) &&
  !checkEquality (dropRead 174 ⟨18, [.cur 81, .cur 19, .cur 142], .cur 138, 1⟩) &&
  !checkEquality (dropZero 175 (eq 95 (.cur 44))) &&
  !checkEquality (dropZero 177 (guardedZero 0 (.mul (.cur 68)
    (.add (.lit 1) (.mul (.cur 64) (.lit (-1))))))) &&
  !checkEquality (edit 173 fun a => { a with id := 174 })

/-- The providers of a rule AIR in the routing inventory: mode zero under
the row gate, and mode one under the strict gate. -/
def Header.Provides (h : Header) (route : Route) : Prop :=
  (route.message = [.cur h.left, .cur h.right, .lit 0, .cur h.rank] ∧
    route.gate.Live = fun r => cell r.cur 0 = 1) ∨
  (route.message = [.cur h.left, .cur h.right, .lit 1, .cur h.rank] ∧
    route.gate.Live = fun r => cell r.cur h.strictGate = 1)

private def gateColumn : Gate → Option Nat
  | .standalone col => some col
  | _ => none

private def providesBool (h : Header) (route : Route) : Bool :=
  (route.message == [.cur h.left, .cur h.right, .lit 0, .cur h.rank] &&
    gateColumn route.gate == some 0) ||
  (route.message == [.cur h.left, .cur h.right, .lit 1, .cur h.rank] &&
    gateColumn route.gate == some h.strictGate)

private theorem provides_of_bool {h : Header} {route : Route}
    (ok : providesBool h route = true) : h.Provides route := by
  have live {col : Nat} (eq : gateColumn route.gate = some col) :
      route.gate.Live = fun r => cell r.cur col = 1 := by
    cases gate : route.gate with
    | standalone c =>
      rw [gate] at eq
      cases Option.some.inj eq
      rfl
    | grouped _ => rw [gate] at eq; cases eq
    | groupedStrict _ _ => rw [gate] at eq; cases eq
  simp only [providesBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ⟨message, gate⟩ | ⟨message, gate⟩
  · exact .inl ⟨message, live gate⟩
  · exact .inr ⟨message, live gate⟩

/-- Every routed provider on a listed rule AIR has the header's layout. -/
theorem provides {rule : Rule} {route : Route} (listed : rule ∈ rules)
    (routed : route ∈ routes) (air : route.air = rule.header.air) :
    rule.header.Provides route := by
  have inventory : rules.all (fun rule => routes.all fun route =>
      route.air != rule.header.air || providesBool rule.header route) = true := by decide
  have ok := List.all_eq_true.mp (List.all_eq_true.mp inventory rule listed) route routed
  simp only [air, bne_self_eq_false, Bool.false_or] at ok
  exact provides_of_bool ok

theorem matches_at {key : OracleCircuit} {rule : Rule} {a : Air}
    (checked : checkEquality key = true) (listed : rule ∈ rules)
    (air : key.circuit.airs[rule.header.air]? = some a) : rule.matches a = true := by
  have present := List.all_eq_true.mp checked rule listed
  simpa only [air] using present

theorem Rule.header_zero {rule : Rule} {a : Air} {e : Swirl.Expr}
    (ok : rule.matches a = true) (required : e ∈ rule.header.zeros) : e ∈ a.zeros := by
  simp only [Rule.matches, Bool.and_eq_true] at ok
  exact List.contains_iff_mem.mp
    (List.all_eq_true.mp ok.1.1.1.2 e (List.mem_append_left _ required))

theorem Rule.zero_mem {rule : Rule} {a : Air} {e : Swirl.Expr}
    (ok : rule.matches a = true) (required : e ∈ rule.zeros) : e ∈ a.zeros := by
  simp only [Rule.matches, Bool.and_eq_true] at ok
  exact List.contains_iff_mem.mp
    (List.all_eq_true.mp ok.1.1.1.2 e (List.mem_append_right _ required))

theorem Rule.read_mem {rule : Rule} {a : Air} {it : Interaction}
    (ok : rule.matches a = true) (required : it ∈ rule.reads) : it ∈ a.interactions := by
  simp only [Rule.matches, Bool.and_eq_true] at ok
  exact of_decide_eq_true (List.all_eq_true.mp ok.1.1.2 it required)

theorem Rule.rank_split {rule : Rule} {a : Air} (ok : rule.matches a = true) :
    Range.splitMatches a (.cur 0) (.cur rule.header.rank)
      (.cur rule.header.rankLow) (.cur rule.header.rankHigh) = true := by
  simp only [Rule.matches, Bool.and_eq_true] at ok
  exact ok.1.2

theorem Rule.split_mem {rule : Rule} {a : Air} {s : Split}
    (ok : rule.matches a = true) (required : s ∈ rule.splits) : s.matches a = true := by
  simp only [Rule.matches, Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.2 s required

end VLean.K.Judgment.Equality
