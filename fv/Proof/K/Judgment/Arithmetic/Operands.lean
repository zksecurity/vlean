import Proof.K.Judgment.Arithmetic.Premises
import Proof.K.Judgment.Arithmetic.Canonical
import Proof.K.NatOp.Inventory

/-! The unit side lookups of the arithmetic reduction rows, and what the
header of `Rule::natural_reduction` states about its operator and its two
operands. The reductions of the operands come from the judgments below
the conclusion. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl Core Core.Families Expressions JudgmentRouting
open Core.Arithmetic Core.Primitive
open Application (Store ExprRequest)
open LevelNorm (Split on eq need natural)
open Normal (Active record)
open Stuck (OptionalRed child boolPoly gated)
open LiteralTyping (pinned ReadsPin)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- What the unit requests of an arithmetic reduction row state, apart
from the stores, the judgments and the ConstType facts.

The Address requests name one signed setup digest. As in
`LiteralTyping.ReadsPin`, the address determines the role of a slot once a
declaration has published its type: `Nat.zero` and `Nat.succ` at
parameters 560 and 592, `Bool.true` and `Bool.false` at 624 and 656, and
the primitive of class `cls + 1` at `NatOp.pinSlots[cls]`.

The NatBounded, NatDigit, NatAdd, NatLogic and NatShift requests are about
the literals that the batch reads at their identifiers. Each row that
sends one of them also reads the NAT records of those identifiers. The
fifth field of a NatShift request is the direction: one for a right
shift.

A NatProduct request is different. `red-nat-mul` does not constrain the
kind of its result, and the division and gcd rows do not constrain the
kind of their quotient and cofactors. Every NatProduct provider reads the
NAT records of its three identifiers (`Rule::natural_product` with
`Rule::literal_length`), so the request states that all three are
literals.

A NatPower request is of the same kind: `red-nat-pow` does not constrain
the kind of its result. The provider of exponent zero reads the NAT
records of the base and of the result, and the other two providers take
the base from a NatPower request and the result from a NatProduct request
(`Rule::natural_power`), so the request states that both are literals.

A NatWords request is about the literal that the batch reads at its
identifier: the second field is the rounded word count that
`literal_hash` authenticates for a NAT record. -/
structure Operations (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop where
  product : ∀ {a b s : F}, ((97, [a, b, s]), (1 : F)) ∈ events →
    ∃ x y v : Literal, readExpr d traces a = x.expr ∧ readExpr d traces b = y.expr ∧
      readExpr d traces s = v.expr ∧ NatProduct x.digits y.digits v.digits
  power : ∀ {a lo hi s : F}, ((100, [a, lo, hi, s]), (1 : F)) ∈ events →
    ∃ x v : Literal, readExpr d traces a = x.expr ∧ readExpr d traces s = v.expr ∧
      NatPower x.digits lo.val hi.val v.digits

structure Helpers (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop
    extends Operations d traces events where
  logic : ∀ {a b s kind n : F} {x y v : Literal}, ((98, [a, b, s, kind, n]), (1 : F)) ∈ events →
    readExpr d traces a = x.expr → readExpr d traces b = y.expr →
    readExpr d traces s = v.expr → NatLogic x.digits y.digits v.digits kind.val n.val
  shift : ∀ {a s q bits n : F} {right : Bool} {x v : Literal},
    ((99, [a, s, q, bits, if right then 1 else 0, n]), (1 : F)) ∈ events →
    readExpr d traces a = x.expr → readExpr d traces s = v.expr →
    NatShift x.digits v.digits q.val bits.val right n.val
  digit : ∀ {id pos value : F} {x : Literal}, ((95, [id, pos, value]), (1 : F)) ∈ events →
    readExpr d traces id = x.expr → digit x.digits pos.val = value.val
  add : ∀ {a b s n : F} {x y v : Literal}, ((96, [a, b, s, n, 0]), (1 : F)) ∈ events →
    readExpr d traces a = x.expr → readExpr d traces b = y.expr →
    readExpr d traces s = v.expr → NatAdd x.digits y.digits v.digits n.val false
  words : ∀ {id w : F} {x : Literal}, ((101, [id, w]), (1 : F)) ∈ events →
    readExpr d traces id = x.expr → x.words = w.val

structure Pins (params : Array F) (refs : References) (env : Environment) : Prop where
  boolTrue : LiteralTyping.PublishedPin params refs env 624 fun i => env.boolCtorAddress i = some true
  boolFalse : LiteralTyping.PublishedPin params refs env 656 fun i => env.boolCtorAddress i = some false
  operator : ∀ {cls start : Nat}, NatOp.pinSlots[cls]? = some start →
    LiteralTyping.PublishedPin params refs env start fun i => env.natOpClass i = cls + 1

structure Reads (params : Array F) (d : Decoders) (env : Environment)
    (traces : List (Option Trace)) (events : List Event) : Prop
    extends Helpers d traces events where
  bounded : LiteralTyping.ReadsNatBounded d traces events
  ctors : LiteralTyping.ReadsNatCtorPins params d env events
  boolTrue : ReadsPin params d events env 624 fun slot => env.boolCtorAddress slot = some true
  boolFalse : ReadsPin params d events env 656 fun slot => env.boolCtorAddress slot = some false
  operator : ∀ {cls start : Nat}, NatOp.pinSlots[cls]? = some start →
    ReadsPin params d events env start fun slot => env.natOpClass slot = cls + 1

/-- The reads that do not depend on an implicit primitive address. The rows
take the address reads of `Nat.zero`, `Nat.succ` and the two Booleans
separately, each at the parameters that the row requests. -/
structure RowReads (params : Array F) (d : Decoders) (env : Environment)
    (traces : List (Option Trace)) (events : List Event) : Prop
    extends Helpers d traces events where
  bounded : LiteralTyping.ReadsNatBounded d traces events
  operator : ∀ {cls start : Nat}, NatOp.pinSlots[cls]? = some start →
    ReadsPin params d events env start fun slot => env.natOpClass slot = cls + 1

theorem Reads.row {params : Array F} {d : Decoders} {env : Environment}
    {traces : List (Option Trace)} {events : List Event}
    (reads : Reads params d env traces events) : RowReads params d env traces events :=
  ⟨reads.toHelpers, reads.bounded, reads.operator⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- The operator and operands of a binary arithmetic row: the subject is
the operator of class `cls` applied to both arguments, each argument and
its literal have a common reduct, and both sides of the conclusion are
closed. -/
structure Operands (Γ : Context) (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (b : Binary) (cls : Nat) (x y : Literal) (left right : ReadFlags) (t : VLean.Expr)
    (p : Nat) : Prop where
  subject : readExpr d traces (cell r.cur b.e) =
    app₂ (d.slot (cell r.cur b.slot)) (readExpr d traces (cell r.cur b.a))
      (readExpr d traces (cell r.cur b.b))
  address : Γ.1.natOpClass (d.slot (cell r.cur b.slot)) = cls
  decl : Γ.1.constType (d.slot (cell r.cur b.slot)) 0 t p
  litA : readExpr d traces (cell r.cur b.litA) = x.expr
  lenA : x.digits.length = (cell r.cur (b.litA + 2)).val
  boundA : (cell r.cur (b.litA + 2)).val < 2 ^ 28
  litB : readExpr d traces (cell r.cur b.litB) = y.expr
  lenB : y.digits.length = (cell r.cur (b.litB + 2)).val
  boundB : (cell r.cur (b.litB + 2)).val < 2 ^ 28
  leftSteps : left.steps (Recursive.Red (Recursive.Full Γ.1 Γ.2))
    (readExpr d traces (cell r.cur b.a)) x.expr (readExpr d traces (cell r.cur b.aw))
  leftSkips : left.skips (readExpr d traces (cell r.cur b.a)) x.expr
    (readExpr d traces (cell r.cur b.aw))
  rightSteps : right.steps (Recursive.Red (Recursive.Full Γ.1 Γ.2))
    (readExpr d traces (cell r.cur b.b)) y.expr (readExpr d traces (cell r.cur b.bw))
  rightSkips : right.skips (readExpr d traces (cell r.cur b.b)) y.expr
    (readExpr d traces (cell r.cur b.bw))
  closed : closedPair (readExpr d traces (cell r.cur b.e)) (readExpr d traces (cell r.cur b.out))

/-- The header of a binary arithmetic member. -/
theorem operands {b : Binary} {air mult : Nat} {zs : List Swirl.Expr} {rs : List Interaction}
    {ss : List Split} {cls : Nat}
    (h : Active params events (b.member air mult zs rs ss) r)
    (store : Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (routing : Routing key params pvs traces events)
    (pin : ReadsPin params d events Γ.1 b.pin fun slot => Γ.1.natOpClass slot = cls)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur b.rank).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur b.rank).val) :
    ∃ x y left right t p, Operands Γ d traces r b cls x y left right t p := by
  have inZ : ∀ e ∈ b.zeros, e ∈ (b.member air mult zs rs ss).zeros :=
    fun _ mem => List.mem_append_left _ mem
  have inR : ∀ it ∈ b.reads, it ∈ (b.member air mult zs rs ss).reads :=
    fun _ mem => List.mem_append_left _ mem
  have inS : ∀ s ∈ b.splits, s ∈ (b.member air mult zs rs ss).splits :=
    fun _ mem => List.mem_append_left _ mem
  have opZ : ∀ e ∈ b.operator.zeros b.sel, e ∈ (b.member air mult zs rs ss).zeros :=
    fun e mem => inZ e (List.mem_append_left _ (List.mem_append_right _ mem))
  have opR : ∀ it ∈ b.operator.reads b.sel, it ∈ (b.member air mult zs rs ss).reads :=
    fun it mem => inR it (List.mem_append_left _ (List.mem_append_right _ mem))
  have own : natural b.sel b.rank ∈ (b.member air mult zs rs ss).splits :=
    inS _ (by simp [Binary.splits])
  have opS : b.operator.split b.sel b.rank ∈ (b.member air mult zs rs ss).splits :=
    inS _ (by simp [Binary.splits])
  have outer := store.app (h.expr (start := b.e) (inR _ (by simp [Binary.reads]))).fields
    (h.column (rhs := k 4) (inZ _ (by simp [Binary.zeros])))
  have inner := store.app (h.expr (start := b.f) (inR _ (by simp [Binary.reads]))).fields
    (h.column (rhs := k 4) (inZ _ (by simp [Binary.zeros])))
  have fn : cell r.cur (b.e + 2) = cell r.cur b.f :=
    h.column (rhs := c b.f) (inZ _ (by simp [Binary.zeros]))
  have arg : cell r.cur (b.e + 3) = cell r.cur b.b :=
    h.column (rhs := c b.b) (inZ _ (by simp [Binary.zeros]))
  have head : cell r.cur (b.f + 2) = cell r.cur b.op :=
    h.column (rhs := c b.op) (inZ _ (by simp [Binary.zeros]))
  have first : cell r.cur (b.f + 3) = cell r.cur b.a :=
    h.column (rhs := c b.a) (inZ _ (by simp [Binary.zeros]))
  have const := constant h store levels (p := b.operator) opZ opR
  have declared := pinnedDeclared h store.batch ranks (p := b.operator) opR own opS decl ih
  have role := pinnedRole h store.batch ranks (p := b.operator) opR own opS decl ih pin
  obtain ⟨x, litA, lenA, boundA⟩ := literal h store literals (start := b.litA)
    (inR _ (by simp [Binary.reads])) (inZ _ (by simp [Binary.zeros]))
  obtain ⟨y, litB, lenB, boundB⟩ := literal h store literals (start := b.litB)
    (inR _ (by simp [Binary.reads])) (inZ _ (by simp [Binary.zeros]))
  have site (s : OptionalRed) (listed : s ∈ b.sites) :
      Reduces Γ (readExpr d traces (cell r.cur s.input)) (readExpr d traces (cell r.cur s.output)) :=
    Stuck.optionalRed h routing (site := s) (parent := b.rank)
      (fun e mem => inZ e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, listed, mem⟩)))
      (inR _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, listed, rfl⟩))) own
      (inS _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, listed, rfl⟩))) ih
  have redA := site b.redA (by simp [Binary.sites])
  have redLitA := site b.redLitA (by simp [Binary.sites])
  have redB := site b.redB (by simp [Binary.sites])
  have redLitB := site b.redLitB (by simp [Binary.sites])
  change Reduces Γ (readExpr d traces (cell r.cur b.litA)) _ at redLitA
  change Reduces Γ (readExpr d traces (cell r.cur b.litB)) _ at redLitB
  rw [litA] at redLitA
  rw [litB] at redLitB
  obtain ⟨left, leftSteps, leftSkips⟩ := flags redA redLitA
  obtain ⟨right, rightSteps, rightSkips⟩ := flags redB redLitB
  refine ⟨x, y, left, right, _, _, ?_, role, declared, litA, lenA, boundA, litB, lenB, boundB,
    leftSteps, leftSkips, rightSteps, rightSkips,
    closed h store (inR _ (by simp [Binary.reads])) (inR _ (by simp [Binary.reads]))
      (inZ _ (by simp [Binary.zeros])) (inZ _ (by simp [Binary.zeros]))⟩
  rw [outer, fn, arg, inner, head, first]
  change VLean.Expr.app (.app (readExpr d traces (cell r.cur b.operator.head)) _) _ = _
  rw [const]
  rfl

/-- The conclusion of a binary arithmetic row from the rule that the row
checks on the operator applied to both arguments. -/
theorem Operands.red {b : Binary} {cls : Nat} {x y : Literal} {left right : ReadFlags}
    {t : VLean.Expr} {p : Nat} (ops : Operands Γ d traces r b cls x y left right t p)
    {out : VLean.Expr} (result : readExpr d traces (cell r.cur b.out) = out)
    (row : closedPair (app₂ (d.slot (cell r.cur b.slot)) (readExpr d traces (cell r.cur b.a))
        (readExpr d traces (cell r.cur b.b))) out →
      Recursive.BaseRow Γ.1 (Recursive.Full Γ.1 Γ.2) (.red (app₂ (d.slot (cell r.cur b.slot))
        (readExpr d traces (cell r.cur b.a)) (readExpr d traces (cell r.cur b.b))) out)) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur b.e)) (readExpr d traces (cell r.cur b.out)) := by
  have cl := ops.closed
  rw [ops.subject, result] at cl ⊢
  exact Recursive.baseFull (row cl)

variable {m : LevelNorm.Member}

/-- A limb is below the base, and the limb past the end of a literal is
zero. -/
theorem digit_lt (xs : Digits) (i : Nat) : digit xs i < 16777216 := (xs[i]?.getD 0).isLt

theorem digit_of_le {xs : Digits} {i : Nat} (past : xs.length ≤ i) : digit xs i = 0 := by
  unfold digit
  rw [List.getElem?_eq_none past]
  rfl

/-- `Rule::product_digit`: the column of the gadget holds the limb of the
literal at the index of the gadget, which is zero past the end. -/
theorem digitAt (h : Active params events m r) (reads : RowReads params d Γ.1 traces events)
    {g : Digit} {x : Literal} (read : readExpr d traces (cell r.cur g.id) = x.expr)
    (length : x.digits.length = (cell r.cur g.count).val)
    (bound : (cell r.cur g.count).val < 2 ^ 28)
    (zs : ∀ e ∈ g.zeros m.selector, e ∈ m.zeros) (sent : g.request m.selector ∈ m.reads)
    (ss : ∀ s ∈ g.splits m.selector, s ∈ m.splits) :
    digit x.digits g.index.val = (cell r.cur g.value).val := by
  obtain ⟨b, isBit⟩ := Stuck.bit h (col := g.bit) (zs _ (by simp [Digit.zeros]))
  have less : cell r.cur g.bit = cell r.cur (g.bit + 1) :=
    h.column (rhs := c (g.bit + 1)) (zs _ (by simp [Digit.zeros]))
  have gate : cell r.cur g.bit = cell r.cur (g.bit + 6) :=
    h.column (rhs := c (g.bit + 6)) (zs _ (by simp [Digit.zeros]))
  cases b
  · have off : cell r.cur (g.bit + 1) = 0 := less.symm.trans isBit
    have closed : cell r.cur (g.bit + 6) = 0 := gate.symm.trans isBit
    have range := h.bound (s := ⟨c m.selector *ₑ (k 1 +ₑ c (g.bit + 1) *ₑ k (-1)),
        if g.second then k 1 +ₑ c g.count *ₑ k (-1) else c g.count *ₑ k (-1),
        g.bit + 4, g.bit + 5⟩) (ss _ (by simp [Digit.splits]))
      (by simp only [total, h.live, off]; decide)
    have short : (cell r.cur g.count).val ≤ g.index.val :=
      Expressions.le28 bound range (by
        unfold Digit.index
        cases g.second <;> simp only [total, ite_true, ite_false, Bool.false_eq_true] <;> grind)
    have value : cell r.cur g.value = 0 :=
      Stuck.gated_zero h (gate := k 1 +ₑ c (g.bit + 6) *ₑ k (-1)) (e := c g.value)
        (zs _ (by simp [Digit.zeros])) (by simp only [total, closed]; decide)
    rw [value, digit_of_le (length ▸ short)]
    rfl
  · have open_ : total params r (c (g.bit + 6)) = 1 := gate.symm.trans isBit
    have request := Stuck.gated_request h sent open_
    simp only [List.map_cons, List.map_nil, total] at request
    exact reads.digit request read

/-- The literal result of an arithmetic row that sends a NatBounded
request for it. -/
theorem boundedResult (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true) (reads : RowReads params d Γ.1 traces events)
    {out : Nat} (sent : record m.selector 3 out 9 ∈ m.reads)
    (kind : eq m.selector (out + 1) (k 9) ∈ m.zeros)
    (request : need m.selector 102 [c out] ∈ m.reads) :
    ∃ v : Literal, readExpr d traces (cell r.cur out) = v.expr ∧
      v.digits.length = (cell r.cur (out + 2)).val ∧ (cell r.cur (out + 2)).val < 2 ^ 28 ∧
      natBounded (decode v.digits) := by
  obtain ⟨v, read, length, bound⟩ := literal h store literals sent kind
  exact ⟨v, read, length, bound, reads.bounded (h.request request) read⟩

/-- `Rule::complete_nat_sum`: the NatAdd request covers both inputs and
the output. -/
theorem sum (h : Active params events m r) (reads : RowReads params d Γ.1 traces events)
    {ia ib iv : Nat} {g : Largest} {a b v : Literal}
    (readA : readExpr d traces (cell r.cur ia) = a.expr)
    (lenA : a.digits.length = (cell r.cur g.left).val)
    (boundA : (cell r.cur g.left).val < 2 ^ 28)
    (readB : readExpr d traces (cell r.cur ib) = b.expr)
    (lenB : b.digits.length = (cell r.cur g.right).val)
    (boundB : (cell r.cur g.right).val < 2 ^ 28)
    (readV : readExpr d traces (cell r.cur iv) = v.expr)
    (lenV : v.digits.length = (cell r.cur g.last).val)
    (boundV : (cell r.cur g.last).val < 2 ^ 28)
    (zs : ∀ e ∈ g.zeros m.selector, e ∈ m.zeros) (ss : ∀ s ∈ g.splits m.selector, s ∈ m.splits)
    (sent : need m.selector 96 [c ia, c ib, c iv, g.value, k 0] ∈ m.reads) :
    Primitive.Sum a b v := by
  have length := largest h zs ss boundA boundB boundV
  have request := h.request sent
  simp only [List.map_cons, List.map_nil, total] at request
  have add := reads.add request readA readB readV
  unfold Primitive.Sum
  rw [lenA, lenB, lenV, ← length]
  exact add

/-- A NatProduct request: its three identifiers are literals in the
product relation. -/
theorem product (h : Active params events m r) (reads : RowReads params d Γ.1 traces events)
    {ia ib iv : Nat} (sent : need m.selector 97 [c ia, c ib, c iv] ∈ m.reads) :
    ∃ a b v : Literal, readExpr d traces (cell r.cur ia) = a.expr ∧
      readExpr d traces (cell r.cur ib) = b.expr ∧ readExpr d traces (cell r.cur iv) = v.expr ∧
      NatProduct a.digits b.digits v.digits := by
  have request := h.request sent
  simp only [List.map_cons, List.map_nil, total] at request
  exact reads.product request

/-- The NatLogic request of a logic row covers both inputs and the output. -/
theorem logic (h : Active params events m r) (reads : RowReads params d Γ.1 traces events)
    {ia ib iv : Nat} {kind : F} {g : Largest} {a b v : Literal}
    (readA : readExpr d traces (cell r.cur ia) = a.expr)
    (lenA : a.digits.length = (cell r.cur g.left).val)
    (boundA : (cell r.cur g.left).val < 2 ^ 28)
    (readB : readExpr d traces (cell r.cur ib) = b.expr)
    (lenB : b.digits.length = (cell r.cur g.right).val)
    (boundB : (cell r.cur g.right).val < 2 ^ 28)
    (readV : readExpr d traces (cell r.cur iv) = v.expr)
    (lenV : v.digits.length = (cell r.cur g.last).val)
    (boundV : (cell r.cur g.last).val < 2 ^ 28)
    (zs : ∀ e ∈ g.zeros m.selector, e ∈ m.zeros) (ss : ∀ s ∈ g.splits m.selector, s ∈ m.splits)
    (sent : need m.selector 98 [c ia, c ib, c iv, k kind, g.value] ∈ m.reads) :
    NatLogic a.digits b.digits v.digits kind.val
      (max (max a.digits.length b.digits.length) v.digits.length) := by
  have length := largest h zs ss boundA boundB boundV
  have request := h.request sent
  simp only [List.map_cons, List.map_nil, total] at request
  have result := reads.logic request readA readB readV
  rw [lenA, lenB, lenV, ← length]
  exact result

/-- The provider message of a Red member is its subject, result and rank. -/
theorem message_eq {subject result rank : Nat} {x y n : F}
    (values : [c subject, c result, c rank].map (total params r) = [x, y, n]) :
    cell r.cur subject = x ∧ cell r.cur result = y ∧ cell r.cur rank = n := by
  simpa [total] using values

end VLean.K.Judgment.Arithmetic
