import Spec.TermAdmission.Reserved
import Spec.TermAdmission.ReservedAutoParam
import Spec.Rules.Families.Opening

/-!
# `autoParam` binder annotations: the saturated `Strips` witness and its controls

`Strips annotations` (`rule/family.rs::Rule::annotation`) removes the first argument of a *saturated*
wrapper, recursively; an under- or overapplied wrapper stays intact. The role column that
`Reserved.annotations` reads (`reserved.rs::binder_annotations`) gives `autoParam` arity two.

* `annotations_auto`: a history slot named `autoParam` has annotation arity two;
* `strips_saturated`: `autoParam T stx` strips to `X` whenever `T` strips to `X` (`strips_autoParam`
  for an atomic stripped type);
* `strips_under`, `strips_over`: the one-argument and the three-argument applications are kept;
* `strips_under_only`, `strips_over_only`: they strip to nothing but themselves, so the saturated
  case is the only one that unwraps (the controls).

None of this reads a checker run, the history or a family step.
-/

set_option autoImplicit false
namespace VLean.Core.Families.AutoParamStrips
open VLean.Core VLean.Core.Admission

theorem annotations_auto {h : Reserved.History} {i : Nat}
    (hit : h i = some Reserved.autoParamName) : Reserved.annotations h i = some 2 := by
  simp [Reserved.annotations, hit, Reserved.autoParamName]

theorem annotations_out {h : Reserved.History} {i : Nat}
    (hit : h i = some (ConLeche.Name.str .anonymous "outParam")) : Reserved.annotations h i = some 1 := by
  simp [Reserved.annotations, hit]

private theorem spine_det {e h₁ h₂ : Expr} {a₁ a₂ : List Expr} (s₁ : Spine e h₁ a₁) (s₂ : Spine e h₂ a₂) :
    h₁ = h₂ ∧ a₁ = a₂ := by
  induction s₁ generalizing h₂ a₂ with
  | spine_head e head =>
    cases s₂ with
    | spine_head => exact ⟨rfl,rfl⟩
    | spine_app f a h args function => exact absurd rfl (head f a)
  | spine_app f a h args function ih =>
    cases s₂ with
    | spine_head _ head => exact absurd rfl (head f a)
    | spine_app f' a' h' args' function' =>
      obtain ⟨rfl,rfl⟩ := ih function'
      exact ⟨rfl,rfl⟩

section Spines
variable (a : Nat) (us : List Level)

theorem spine_const : Spine (.const a us) (.const a us) [] := .spine_head _ (fun _ _ => by simp)

theorem spine_one (T : Expr) : Spine (apps (.const a us) [T]) (.const a us) [T] :=
  .spine_app _ _ _ [] (spine_const a us)

theorem spine_two (T x : Expr) : Spine (apps (.const a us) [T, x]) (.const a us) [T, x] :=
  .spine_app _ _ _ [T] (spine_one a us T)

theorem spine_three (T x y : Expr) :
    Spine (apps (.const a us) [T, x, y]) (.const a us) [T, x, y] :=
  .spine_app _ _ _ [T, x] (spine_two a us T x)

end Spines

section Strip
variable {ann : Nat → Option Nat} {a : Nat} (us : List Level) (ha : ann a = some 2)
include ha

/-- **The saturated two-argument witness**: `autoParam T stx` strips to what `T` strips to. -/
theorem strips_saturated {T X : Expr} (x : Expr) (inner : Strips ann T X) :
    Strips ann (apps (.const a us) [T, x]) X :=
  .wrapper (spine_two a us T x) (by simpa using ha) inner

/-- An application with a single argument keeps the wrapper. -/
theorem strips_under (T : Expr) : Strips ann (apps (.const a us) [T]) (apps (.const a us) [T]) :=
  .keep (spine_one a us T) (by
    intro c vs hc
    cases hc
    simp [ha])

/-- An application with three arguments keeps the wrapper. -/
theorem strips_over (T x y : Expr) :
    Strips ann (apps (.const a us) [T, x, y]) (apps (.const a us) [T, x, y]) :=
  .keep (spine_three a us T x y) (by
    intro c vs hc
    cases hc
    simp [ha])

/-- **Control**: an underapplied wrapper strips to nothing but itself. -/
theorem strips_under_only {T out : Expr}
    (h : Strips ann (apps (.const a us) [T]) out) : out = apps (.const a us) [T] := by
  cases h with
  | keep => rfl
  | wrapper spine arity _ =>
    obtain ⟨hc, hargs⟩ := spine_det spine (spine_one a us T)
    obtain ⟨rfl, rfl⟩ := Expr.const.inj hc
    rw [hargs, ha] at arity
    simp at arity

/-- **Control**: an overapplied wrapper strips to nothing but itself. -/
theorem strips_over_only {T x y out : Expr}
    (h : Strips ann (apps (.const a us) [T, x, y]) out) : out = apps (.const a us) [T, x, y] := by
  cases h with
  | keep => rfl
  | wrapper spine arity _ =>
    obtain ⟨hc, hargs⟩ := spine_det spine (spine_three a us T x y)
    obtain ⟨rfl, rfl⟩ := Expr.const.inj hc
    rw [hargs, ha] at arity
    simp at arity

end Strip

/-- A constant that is no wrapper of arity zero stays intact. -/
theorem strips_atom {ann : Nat → Option Nat} {t : Nat} (ht : ann t ≠ some 0) :
    Strips ann (.const t []) (.const t []) :=
  .keep (spine_const t []) (by
    intro c us hc
    cases hc
    simpa using ht)

/-- **The `autoParam T Syntax.missing` binder**, for an atomic type `T = const t []` (not itself a
wrapper): it strips to `T`. -/
theorem strips_autoParam {ann : Nat → Option Nat} {a t : Nat} (us : List Level) (ha : ann a = some 2)
    (ht : ann t ≠ some 0) (x : Expr) :
    Strips ann (apps (.const a us) [.const t [], x]) (.const t []) :=
  strips_saturated us ha x (strips_atom ht)

end VLean.Core.Families.AutoParamStrips
