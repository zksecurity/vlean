import Proof.Families.NestedValueAliasComparison
import Proof.Families.NestedTypedWalk

/-!
# Normalizing a nullary value alias

An ordinary field's type may be a nullary definition alias (`Lean.SyntaxNodeKind := Lean.Name`): the
checker's `whnf` unfolds it once, to a closed rigid value, which is already normal. `ValueNormal` is
the positive normalization judgment that adds this one step to the head beta/zeta judgment
(`HeadNormal`): a head normal form, or a stored nullary alias `const N []` whose value `T` is closed
and rigid, normalized to `T`. `whnf_valueAlias` shows the checker's `whnf .verified eager env d` does
exactly that, at either eagerness; `valueNormal_run` is the normalization interface
(`NormalizationRun`), and `headNormV` the finite producer, decided by `valueAliasDefB` and `rigidB`.
This normalizes only an ordinary field type; it never exposes a container's root.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedValueAliasNormalization
open ConLeche VLean.FamilySoundness.NestedAliasCompare VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedValueAliasComparison VLean.FamilySoundness.NestedHeadReduction
  VLean.FamilySoundness.NestedTermCertificate VLean.FamilySoundness.NestedTypedWalk
  VLean.Families.NestedLiteralWhnf

section Whnf
variable {env : Env} {N : Name} {T : ConLeche.Expr} (vd : ValueAliasDef env N T) {d : Nat}
  (eager : Bool) (hT : TRigid env d T)

include vd hT in
/-- **A nullary value alias normalizes to its closed rigid value**: the checker's `whnf` unfolds the
stored definition once and the value is already normal. -/
theorem whnf_valueAlias :
    ConLeche.whnf .verified eager env d (ConLeche.Expr.const N []) = .ok T := by
  obtain ⟨cv, hint, s, hc, hl, ht⟩ := vd.stored
  obtain ⟨k, hk⟩ : ∃ k, whnfLoopFuel = k + 2 := ⟨4611686018427387902, by unfold whnfLoopFuel; rfl⟩
  have e1 : (pureFns .verified eager env).whnfCore false d (ConLeche.Expr.const N []) =
      .ok (ConLeche.Expr.const N []) :=
    HeadSpine.whnfCore .const (fun cv mI rP isK rules h => by rw [hc] at h; cases h) d false
  have e2 : (pureFns .verified eager env).whnfCore false d T = .ok T := hT.whnfCore eager false
  have hu := unfoldDefinition_none_of_not_unfoldable hT.unfold
  rw [whnf_unfold]
  show whnfLoop (pureFns .verified eager env) env d whnfLoopFuel _ = _
  rw [hk]
  show whnfStep (pureFns .verified eager env) env d (whnfLoop (pureFns .verified eager env) env d (k + 1))
    _ = _
  have second : whnfLoop (pureFns .verified eager env) env d (k + 1) T = .ok T := by
    show whnfStep (pureFns .verified eager env) env d (whnfLoop (pureFns .verified eager env) env d k) T = _
    simp [whnfStep, e2, hT.nat, hu, bind, Except.bind, pure, Except.pure]
  simp [whnfStep, e1, reduceNat_const, vd.unfold, second, bind, Except.bind, pure, Except.pure]

end Whnf

/-! ## The judgment and its interface -/

/-- **Normalization with nullary value aliases**: the head beta/zeta normal form, or a stored nullary
alias normalized to its closed rigid value in one step. -/
def ValueNormal : Normalization := fun env d e nf =>
  HeadNormal env e nf ∨
    ∃ (N : Name) (T : ConLeche.Expr), ValueAliasDef env N T ∧ TRigid env d T ∧
      e = ConLeche.Expr.const N [] ∧ nf = T

/-- **The normalization judgment is run by the checker's `whnf`** (the interface `NormalizationRun`
asks), at the verified mode and either eagerness. -/
theorem valueNormal_run : NormalizationRun ValueNormal := by
  intro env d e nf h
  rcases h with h | ⟨N, T, vd, hT, rfl, rfl⟩
  · exact h.run .verified false d
  · exact whnf_valueAlias vd false hT

theorem valueNormal_run_eager {env : Env} {d : Nat} {e nf : ConLeche.Expr} (h : ValueNormal env d e nf)
    (eager : Bool) : ConLeche.whnf .verified eager env d e = .ok nf := by
  rcases h with h | ⟨N, T, vd, hT, rfl, rfl⟩
  · exact h.run .verified eager d
  · exact whnf_valueAlias vd eager hT

/-- The head normal form is a value normal form. -/
theorem ValueNormal.ofHead {env : Env} {d : Nat} {e nf : ConLeche.Expr} (h : HeadNormal env e nf) :
    ValueNormal env d e nf := Or.inl h

/-! ## The finite producer -/

/-- The finite producer: the head beta/zeta normal form, else a stored nullary alias with a closed
rigid value. -/
def headNormV (env : Env) (fuel : Nat) (e : ConLeche.Expr) : Option ConLeche.Expr :=
  match headNorm env fuel e with
  | some nf => some nf
  | none =>
    match e with
    | .const N [] =>
      match env.find? N with
      | some (.defnInfo _ T _) => if valueAliasDefB env N T && rigidB env T then some T else none
      | _ => none
    | _ => none

theorem headNormV_sound {env : Env} {fuel : Nat} {e nf : ConLeche.Expr} (d : Nat)
    (h : headNormV env fuel e = some nf) : ValueNormal env d e nf := by
  unfold headNormV at h
  cases hh : headNorm env fuel e with
  | some nf' =>
    rw [hh] at h
    have := Option.some.inj h
    subst this
    exact Or.inl (headNorm_sound fuel e _ hh)
  | none =>
    rw [hh] at h
    cases e with
    | const N us =>
      cases us with
      | cons u us => simp at h
      | nil =>
        simp only at h
        cases hf : env.find? N with
        | none => simp [hf] at h
        | some ci =>
          cases ci with
          | defnInfo cv T hint =>
            simp only [hf] at h
            split at h
            · rename_i hb
              have := Option.some.inj h
              subst this
              simp only [Bool.and_eq_true] at hb
              exact Or.inr ⟨N, _, valueAliasDefB_sound hb.1, rigidB_sound hb.2 d, rfl, rfl⟩
            · simp at h
          | _ => simp [hf] at h
    | _ => simp at h

/-! ## A smoke test: `SyntaxNodeKind` normalizes to `Name` -/

private def smokeName : ConLeche.Name := .str .anonymous "Name"
private def smokeKind : ConLeche.Name := .str .anonymous "SyntaxNodeKind"

private def smokeEnv : Env :=
  ⟨[.indInfo ⟨smokeName, [], .sort (.succ .zero)⟩ {},
    .defnInfo ⟨smokeKind, [], .sort (.succ .zero)⟩ (.const smokeName []) .abbrev], []⟩

example : headNormV smokeEnv 8 (.const smokeKind []) = some (.const smokeName []) := by decide +kernel

end VLean.FamilySoundness.NestedValueAliasNormalization
