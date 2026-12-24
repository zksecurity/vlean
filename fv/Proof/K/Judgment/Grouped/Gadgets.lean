import Proof.K.Judgment.Grouped.NatSafe

/-! Arithmetic gadgets of the DefEq members of AIR 234: products, zero
tests under a gate, optional premises, and the readings of the level array
and NatOp records that `Rule::primitive` consults. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store ExprRequest)
open Normal (Active)
open Stuck (complement OptionalRed)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

theorem shifted_zero (tag x : F) : -tag + x = 0 ↔ x = tag := by
  constructor <;> intro e <;> grind

theorem val_zero_iff (x : F) : x.val = 0 ↔ x = 0 :=
  ⟨fun e => Fin.ext e, fun e => by rw [e]; rfl⟩

theorem val_fifteen_iff (x : F) : x.val = 15 ↔ x = 15 :=
  ⟨fun e => Fin.ext e, fun e => by rw [e]; rfl⟩

theorem prod_eq (h : Active params events m r) {x y : Swirl.Expr} {out : Nat}
    (mem : product m.selector x y out ∈ m.zeros) :
    cell r.cur out = total params r x * total params r y := by
  have zero := h.poly (e := x *ₑ y -ₑ c out) mem
  simp only [total] at zero
  grind

/-- The indicator of a zero test under an enabled gate. -/
theorem gated_test (h : Active params events m r) {gate value : Swirl.Expr} {bit prod : Nat}
    (mem : ∀ e ∈ gatedTests m.selector gate value bit prod, e ∈ m.zeros)
    (enabled : total params r gate = 1) :
    cell r.cur bit = if total params r value = 0 then 1 else 0 := by
  have first := prod_eq h (x := value) (y := c bit) (out := prod)
    (mem _ (by simp [gatedTests]))
  have second := prod_eq h (x := value) (y := c (bit+1)) (out := prod+1)
    (mem _ (by simp [gatedTests]))
  have zero := Stuck.gated_zero h (gate := gate) (e := c prod)
    (mem _ (by simp [gatedTests])) enabled
  have inverse := Stuck.gated_zero h (gate := gate) (e := c (prod+1) -ₑ complement bit)
    (mem _ (by simp [gatedTests])) enabled
  simp only [total, complement] at first second zero inverse
  split
  · next same =>
    rw [same] at second
    grind
  · next different =>
    rw [first] at zero
    exact ((babyBear_mul_eq_zero _ _).mp zero).resolve_left different

/-- An optional premise is present exactly where its two identifiers differ. -/
theorem optional_gate (h : Active params events m r) {site : OptionalRed}
    (test : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros) :
    (cell r.cur site.input = cell r.cur site.output ∧ total params r site.gate = 0) ∨
    (cell r.cur site.input ≠ cell r.cur site.output ∧ total params r site.gate = 1) := by
  have indicator := h.test (value := site.difference) (bit := site.bit) (inverse := site.bit+1)
    (fun e mem => test e (List.mem_append_left _ mem))
  have gatePoly := h.poly (e := complement site.bit -ₑ site.gate)
    (test _ (List.mem_append_right _ (List.mem_singleton_self _)))
  simp only [complement, OptionalRed.gate, total] at gatePoly ⊢
  by_cases same : cell r.cur site.input = cell r.cur site.output
  · have zero : total params r site.difference = 0 := by
      unfold OptionalRed.difference
      split <;> simp only [total] <;> grind
    rw [ite_eq_left zero] at indicator
    exact .inl ⟨same, by grind⟩
  · have nonzero : total params r site.difference ≠ 0 := by
      intro zero
      apply same
      unfold OptionalRed.difference at zero
      split at zero <;> simp only [total] at zero <;> grind
    rw [ite_eq_right nonzero] at indicator
    exact .inr ⟨same, by grind⟩

/-- A level array reads as the empty list exactly where its record has the
nil tag. -/
theorem levels_nil_iff (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) {i tag p e n l : F}
    (sent : ((6, [i, tag, p, e, n, l]), (1 : F)) ∈ events) : d.readLevels i = [] ↔ tag = 0 := by
  have view := Arrays.view (b := .level) store.batch store.arrays sent
  rcases view.cases with ⟨zero, nil⟩ | ⟨one, _, snoc⟩
  · exact ⟨fun _ => zero, fun _ => by simp [reader, Arrays.readLevels, nil]⟩
  · constructor
    · intro empty
      rw [reader] at empty
      simp [Arrays.readLevels, snoc] at empty
    · intro zero
      rw [one] at zero
      exact absurd zero (by decide)

/-- With both directions observed, the class of a unit NatOp record is the
class of the environment at its slot. -/
theorem class_eq {env : Environment} (classes : ReadsPrimitive d env events)
    (natOp : Shape.ReadsNatOp d env events) {slot cls elim : F}
    (sent : ((147, [slot, cls, elim]), (1 : F)) ∈ events) :
    env.natOpClass (d.slot slot) = cls.val := by
  by_cases zero : cls = 0
  · by_contra different
    have same := natOp.natOpClass sent (by rw [zero] at different; exact different)
    exact different same.symm
  · exact classes sent zero

theorem primitiveClass_binary (env : Environment) (slot : Nat) (us : List Level)
    (y x : VLean.Expr) :
    primitiveClass env (.app (.app (.const slot us) y) x) =
      if us = [] then (if env.natOpClass slot = 15 then 0 else env.natOpClass slot) else 0 := by
  cases us <;> simp [primitiveClass]

theorem primitiveClass_unary (env : Environment) (slot : Nat) (us : List Level)
    (x : VLean.Expr) :
    primitiveClass env (.app (.const slot us) x) =
      if us = [] then (if env.natOpClass slot = 15 then 15 else 0) else 0 := by
  cases us <;> simp [primitiveClass]

theorem primitiveClass_app_other (env : Environment) (g y x : VLean.Expr)
    (notConst : ∀ slot us, g ≠ .const slot us) :
    primitiveClass env (.app (.app g y) x) = 0 := by
  cases g <;> first | rfl | exact absurd rfl (notConst _ _)

theorem primitiveClass_other (env : Environment) (fn x : VLean.Expr)
    (notApp : ∀ g y, fn ≠ .app g y) (notConst : ∀ slot us, fn ≠ .const slot us) :
    primitiveClass env (.app fn x) = 0 := by
  cases fn <;> first | rfl | exact absurd rfl (notApp _ _) | exact absurd rfl (notConst _ _)

theorem primitiveClass_not_app (env : Environment) (e : VLean.Expr)
    (notApp : ∀ f x, e ≠ .app f x) : primitiveClass env e = 0 := by
  cases e <;> first | rfl | exact absurd rfl (notApp _ _)

/-- A record that is not tagged APP does not read as an application. -/
theorem not_app_read (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F} (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events)
    (kind : tag ≠ 4) : ∀ g arg, readExpr d traces i ≠ .app g arg :=
  fun _ _ shape => kind (store.app_fields sent shape).1

/-- A record that is not tagged CONST does not read as a constant. -/
theorem not_const_read (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F} (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events)
    (kind : tag ≠ 3) : ∀ slot us, readExpr d traces i ≠ .const slot us :=
  fun _ _ shape => kind (store.const_fields sent shape).1

/-- A record tagged CONST reads as the constant of its two fields. -/
theorem const_record (store : Store key params pvs heights traces events d)
    {i tag x y z l f p a : F} (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events)
    (kind : tag = 3) : readExpr d traces i = .const (d.slot x) (d.readLevels y) := by
  obtain ⟨row, same, ht, hx, hy⟩ := store.read_ctor sent
  simpa [construct, ht, hx, hy, kind] using same

end VLean.K.Judgment.Grouped
