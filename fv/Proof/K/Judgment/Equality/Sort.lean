import Proof.K.Judgment.Equality.Premises

/-! Term interpretation of the DefEq sort providers, AIR 176. Both operands
are sort records and both levels have the same normal form. The rule has
no judgment premise. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality

open Swirl Core Core.Families JudgmentRouting
open Point (Reading)

/-- Either provider of AIR 176 gives the conversion of its message in the
requested mode. -/
theorem defeq_of_sort {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {x y k : F} {mode : Bool} {d : Reading}
    (Γ : Context)
    (inventory : checkEquality key = true)
    (store : ReadsTerms d events) (norms : LevelNorms d events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 176) :
    DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode := by
  obtain ⟨active, rfl, rfl, rfl, strict, _, allowed⟩ :=
    opened inventory (rule := sort) (.tail _ (.tail _ (.tail _ (.head _)))) provider air
  have leftClosed := active.closed store (start := 1) (by decide) (by decide)
  have rightClosed := active.closed store (start := 10) (by decide) (by decide)
  have leftSort := active.sort store (start := 1) (level := 29)
    (by decide) (by decide) (by decide)
  have rightSort := active.sort store (start := 10) (level := 36)
    (by decide) (by decide) (by decide)
  rw [leftSort] at leftClosed
  rw [rightSort] at rightClosed
  have same := base (Γ := Γ) (.defeq_sort _ _ _ strict mode
    (active.norm norms (level := 29) (normal := 19) (by decide))
    (active.norm norms (level := 36) (normal := 19) (by decide))
    ⟨leftClosed, rightClosed, allowed⟩)
  rw [← leftSort, ← rightSort] at same
  exact same

#print axioms defeq_of_sort

end VLean.K.Judgment.Equality
