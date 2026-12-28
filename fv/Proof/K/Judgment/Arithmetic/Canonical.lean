import Spec.Rules.NatLiteral

/-! Canonical limbs are determined by the number they denote, so two
literals with one expression are equal. A helper request names its
literals by their identifiers; this identifies them with the literals that
a row reads at the same identifiers. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Core.Arithmetic Core.Primitive

theorem tail_canonical {x : Fin base} {xs : Digits} (canonical : (x :: xs).getLast? ≠ some 0) :
    xs.getLast? ≠ some 0 := by
  cases xs with
  | nil => simp
  | cons y ys => simpa only [List.getLast?_cons_cons] using canonical

theorem nil_of_decode_zero : ∀ {xs : Digits}, xs.getLast? ≠ some 0 → decode xs = 0 → xs = []
  | [], _, _ => rfl
  | x :: xs, canonical, zero => by
    have sum : x.val + 16777216 * decode xs = 0 := zero
    have tail : xs = [] := nil_of_decode_zero (tail_canonical canonical) (by omega)
    subst tail
    have head : x = 0 := Fin.ext (show x.val = 0 by omega)
    exact absurd (by simp [head]) canonical

theorem digits_eq_of_decode : ∀ {xs ys : Digits}, xs.getLast? ≠ some 0 → ys.getLast? ≠ some 0 →
    decode xs = decode ys → xs = ys
  | [], _, _, canonical, same => (nil_of_decode_zero canonical same.symm).symm
  | _ :: _, [], canonical, _, same => nil_of_decode_zero canonical same
  | x :: xs, y :: ys, canonicalX, canonicalY, same => by
    have sum : x.val + 16777216 * decode xs = y.val + 16777216 * decode ys := same
    have boundX : x.val < 16777216 := x.isLt
    have boundY : y.val < 16777216 := y.isLt
    have head : x = y := Fin.ext (by omega)
    have tail : xs = ys :=
      digits_eq_of_decode (tail_canonical canonicalX) (tail_canonical canonicalY) (by omega)
    rw [head, tail]

/-- Two literals with one expression are one literal. -/
theorem literal_eq {x y : Literal} (same : x.expr = y.expr) : x = y := by
  have value : decode x.digits = decode y.digits := by
    simpa only [Literal.expr, VLean.Expr.natLit.injEq] using same
  have digits := digits_eq_of_decode x.canonical y.canonical value
  cases x
  cases y
  simp only at digits
  subst digits
  rfl

end VLean.K.Judgment.Arithmetic
