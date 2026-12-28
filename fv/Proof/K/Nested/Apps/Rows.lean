import Proof.K.Nested.Apps.Inventory
import Proof.K.Nested.Apps.Semantics
import Proof.K.LevelMax.Records

set_option autoImplicit false
namespace VLean.K.Nested.Apps
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active)
open LevelNorm (Member on eq need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {m : Member} {r : Frame}

/-- The constructor payload of a selected expression request. Literal data
come from the unique store row, as in the shared expression decoder. -/
theorem expr_at (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (mem : exprRecord m.selector start ∈ m.reads) :
    ∃ row : Array F,
      readExpr d traces (cell r.cur start) =
        construct d (readExpr d traces) (cell r.cur start) row ∧
      cell row 9 = cell r.cur (start + 1) ∧ cell row 10 = cell r.cur (start + 2) ∧
      cell row 11 = cell r.cur (start + 3) ∧ cell row 12 = cell r.cur (start + 4) :=
  store.batch.unit_constructor store.expressions store.agrees (live.expr mem).fields

/-- An expression record denotes the bvar-0 sentinel exactly when its
kind and index fields specify it. The checked kind rules exclude the
decoder's default branch. -/
theorem sentinel_iff (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F}
    (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events) :
    readExpr d traces i = .bvar 0 ↔ tag = 0 ∧ x = 0 := by
  obtain ⟨arity, _, _, found⟩ := store.batch.lookupExpr sent
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  have checked := store.batch.checkedRow store.expressions found
  have kind : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨
      tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9 ∨ tag = 10 := by
    rw [fields.1]
    fin_cases arity
    · exact .inl checked.kind0
    · rcases checked.kind1 with h | h | h <;> simp [h]
    · rcases checked.kind2 with h | h | h | h | h <;> simp [h]
    · rcases checked.kind3 with h | h <;> simp [h]
  obtain ⟨row, decoded, ht, hx, _, _⟩ :=
    store.batch.unit_constructor store.expressions store.agrees sent
  rw [decoded]
  rcases kind with h | h | h | h | h | h | h | h | h | h | h <;>
    simp [construct, ht, hx, h, Core.Primitive.Literal.expr]

/-- A literal guard accepts exactly the two literal constructor tags. -/
theorem literal_tag (live : Active params events m r) {kind result : Nat}
    (constraints : ∀ p ∈ leafTests m.selector kind result, p ∈ m.zeros) :
    cell r.cur kind = 9 ∨ cell r.cur kind = 10 := by
  have clear := live.poly (e := c result) (constraints _ (by simp [leafTests]))
  have z := live.poly (e := .sub (.mul (.add (k (-9)) (c kind))
      (.add (k (-10)) (c kind))) (c result)) (constraints _ (by simp [leafTests]))
  simp only [total] at clear z
  rw [clear, sub_zero] at z
  exact (LevelMax.one_of_two z).imp LevelMax.eq_of_shift LevelMax.eq_of_shift

theorem leaf_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events m r) {start : Nat}
    (mem : exprRecord m.selector start ∈ m.reads)
    (tag : cell r.cur (start+1) = 0 ∨ cell r.cur (start+1) = 2 ∨
      cell r.cur (start+1) = 3 ∨ cell r.cur (start+1) = 9 ∨ cell r.cur (start+1) = 10)
    (f : Nat → Option VLean.Expr) :
    readExpr d traces (cell r.cur start) = replaceFVars f (readExpr d traces (cell r.cur start)) := by
  obtain ⟨row, value, ht, _, _, _⟩ := expr_at store live mem
  rw [value]
  rcases tag with h | h | h | h | h <;>
    simp [construct, ht, h, Core.Primitive.Literal.expr, replaceFVars]

/-- A recursive call may be interpreted once its input is smaller than the
selected row's input term. This uses the size of the checked decoded term. -/
def ChildReads (params : Array F) (events : List Event) (r : Frame) (op : Operation)
    (read : F → VLean.Expr) (e : Nat) (f : Nat → Option VLean.Expr) : Prop :=
  ∀ old new : Nat, sizeOf (read (cell r.cur old)) < sizeOf (read (cell r.cur e)) →
    ((op.bus, (op.message old new).map (total params r)), (1 : F)) ∈ events →
    read (cell r.cur new) = replaceFVars f (read (cell r.cur old))

theorem binary_of_live (store : Store key params pvs heights traces events d)
    {op : Operation} {sel e out a b a' b' air mult : Nat} {tag : F}
    (kind : tag = 4 ∨ tag = 5 ∨ tag = 6)
    (live : Active params events (compound op sel tag e out [(a, a'), (b, b')] air mult) r)
    {f : Nat → Option VLean.Expr}
    (rec : ChildReads params events r op (readExpr d traces) e f) :
    readExpr d traces (cell r.cur out) = replaceFVars f (readExpr d traces (cell r.cur e)) := by
  have inTag := live.column (col := e+1) (rhs := k tag) (by simp [compound])
  have outTag := live.column (col := out+1) (rhs := k tag) (by simp [compound])
  rcases kind with h | h | h <;> subst tag
  all_goals
    obtain ⟨row, value, ht, hx, hy, _⟩ := expr_at store live (start := e) (by simp [compound])
    obtain ⟨row', value', ht', hx', hy', _⟩ := expr_at store live (start := out) (by simp [compound])
    have xa := live.column (col := e+2) (rhs := c a) (by simp [compound])
    have xb := live.column (col := e+3) (rhs := c b) (by simp [compound])
    have ya := live.column (col := out+2) (rhs := c a') (by simp [compound])
    have yb := live.column (col := out+3) (rhs := c b') (by simp [compound])
    simp only [total] at inTag outTag xa xb ya yb
    simp [construct, ht, hx, hy, inTag, xa, xb] at value
    simp [construct, ht', hx', hy', outTag, ya, yb] at value'
    have ra := rec a a' (by rw [value]; simp +arith) (live.request (by simp [compound]))
    have rb := rec b b' (by rw [value]; simp +arith) (live.request (by simp [compound]))
    rw [value', value, ra, rb]
    rfl

theorem let_of_live (store : Store key params pvs heights traces events d)
    {op : Operation} {sel e out t v b t' v' b' : Nat}
    (live : Active params events (compound op sel 7 e out [(t, t'), (v, v'), (b, b')]) r)
    {f : Nat → Option VLean.Expr}
    (rec : ChildReads params events r op (readExpr d traces) e f) :
    readExpr d traces (cell r.cur out) = replaceFVars f (readExpr d traces (cell r.cur e)) := by
  obtain ⟨row, value, ht, hx, hy, hz⟩ := expr_at store live (start := e) (by simp [compound])
  obtain ⟨row', value', ht', hx', hy', hz'⟩ := expr_at store live (start := out) (by simp [compound])
  have inTag := live.column (col := e+1) (rhs := k 7) (by simp [compound])
  have outTag := live.column (col := out+1) (rhs := k 7) (by simp [compound])
  have xt := live.column (col := e+2) (rhs := c t) (by simp [compound])
  have xv := live.column (col := e+3) (rhs := c v) (by simp [compound])
  have xb := live.column (col := e+4) (rhs := c b) (by simp [compound])
  have yt := live.column (col := out+2) (rhs := c t') (by simp [compound])
  have yv := live.column (col := out+3) (rhs := c v') (by simp [compound])
  have yb := live.column (col := out+4) (rhs := c b') (by simp [compound])
  simp only [total] at inTag outTag xt xv xb yt yv yb
  simp [construct, ht, hx, hy, hz, inTag, xt, xv, xb] at value
  simp [construct, ht', hx', hy', hz', outTag, yt, yv, yb] at value'
  have rt := rec t t' (by rw [value]; simp +arith) (live.request (by simp [compound]))
  have rv := rec v v' (by rw [value]; simp +arith) (live.request (by simp [compound]))
  have rb := rec b b' (by rw [value]; simp +arith) (live.request (by simp [compound]))
  rw [value', value, rt, rv, rb]
  rfl

theorem proj_of_live (store : Store key params pvs heights traces events d)
    {op : Operation} {sel e out t t' : Nat}
    (live : Active params events (compound op sel 8 e out [(t, t')]) r)
    {f : Nat → Option VLean.Expr}
    (rec : ChildReads params events r op (readExpr d traces) e f) :
    readExpr d traces (cell r.cur out) = replaceFVars f (readExpr d traces (cell r.cur e)) := by
  obtain ⟨row, value, ht, hx, hy, hz⟩ := expr_at store live (start := e) (by simp [compound])
  obtain ⟨row', value', ht', hx', hy', hz'⟩ := expr_at store live (start := out) (by simp [compound])
  have inTag := live.column (col := e+1) (rhs := k 8) (by simp [compound])
  have outTag := live.column (col := out+1) (rhs := k 8) (by simp [compound])
  have xt := live.column (col := e+4) (rhs := c t) (by simp [compound])
  have yt := live.column (col := out+4) (rhs := c t') (by simp [compound])
  have owner := live.column (col := out+2) (rhs := c (e+2)) (by simp [compound])
  have index := live.column (col := out+3) (rhs := c (e+3)) (by simp [compound])
  simp only [total] at inTag outTag xt yt owner index
  simp [construct, ht, hx, hy, hz, inTag, xt] at value
  simp [construct, ht', hx', hy', hz', outTag, yt, owner, index] at value'
  have rt := rec t t' (by rw [value]; simp +arith) (live.request (by simp [compound]))
  rw [value', value, rt]
  rfl

end VLean.K.Nested.Apps
