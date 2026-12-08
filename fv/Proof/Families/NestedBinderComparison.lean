import Proof.Families.NestedTermCertificate
import Proof.Families.NestedLevelCompare

/-!
# Comparing `∀` telescopes whose differing domains are wrapper pairs

`convB env fuel d a b` is a finite positive conversion certificate: two terms are accepted when they
are syntactically equal, `cmpB`-related (level equivalence or an authenticated wrapper pair, both
decided on the concrete terms), or two `∀`s whose telescope `binderB` accepts. `binderB` mirrors the
checker's `defeqBinders` exactly: at each level the domains, the second one opened over the variables
so far and the first opened in the same bulk pass, are accepted by `convB` unless syntactically equal;
the level's variable takes the right domain; the telescope is peeled while both bodies are `∀`s, and
the innermost opened bodies are accepted by `convB`. Every leaf is a concrete, closed, opened term, so no
substitution premise is needed.

`convB_sound` shows that acceptance is the actual `isDefEqCore .verified` answer `true` at either
eagerness. Nothing here calls `whnf`, `isDefEq` or `inferType` to accept; the wrapper leaves rely on
`WrapperDef` lookups (`wrapperB`) and rigid shapes (`rigidB`) of the opened terms. `λ` bodies compare
inferred types as well and are not handled.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedBinderComparison
open VLean.FamilySoundness.NestedTermCertificate VLean.FamilySoundness.NestedTermComparison
  VLean.FamilySoundness.NestedLevelCompare
open ConLeche

mutual
/-- The conversion certificate: leaves are equality or `cmpB`, `∀`s go through `binderB`. -/
def convB (env : Env) (fuel d : Nat) (a b : ConLeche.Expr) : Bool :=
  a == b || cmpB env a b ||
    match h : fuel, a, b with
    | f + 1, .forallE t x, .forallE t' x' => binderB env f d [] t x t' x'
    | _, _, _ => false
termination_by 2 * fuel
decreasing_by omega

/-- The telescope certificate, mirroring `defeqBinders` at `lam = false`. -/
def binderB (env : Env) (fuel depth : Nat) (fvs : List ConLeche.Expr)
    (ty₁ b₁ ty₂ b₂ : ConLeche.Expr) : Bool :=
  (ty₁ == ty₂ || convB env fuel depth (ty₁.instantiateList fvs) (ty₂.instantiateList fvs)) &&
    match h : fuel, b₁, b₂ with
    | f + 1, .forallE t₁' c₁, .forallE t₂' c₂ =>
      binderB env f (depth + 1) (.fvar depth (ty₂.instantiateList fvs) :: fvs) t₁' c₁ t₂' c₂
    | 0, .forallE _ _, .forallE _ _ => false
    | _, _, _ =>
      convB env fuel (depth + 1) (b₁.instantiateList (.fvar depth (ty₂.instantiateList fvs) :: fvs))
        (b₂.instantiateList (.fvar depth (ty₂.instantiateList fvs) :: fvs))
termination_by 2 * fuel + 1
decreasing_by all_goals omega
end

/-! ## Soundness -/

theorem bindersFuel_eq : bindersFuel = 4611686018427387904 := by unfold bindersFuel; rfl

/-- Two `∀`s whose telescope the checker's loop accepts are definitionally equal. -/
theorem isDefEqCore_forall_of_binders (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat)
    {t x t' x' : ConLeche.Expr}
    (h : defeqBinders mode (pureFns mode eager env) false bindersFuel d [] t x t' x' = .ok true) :
    isDefEqCore mode eager env d (.forallE t x) (.forallE t' x') = .ok true := by
  rw [isDefEqCore_unfold]
  by_cases hb : ((Expr.forallE t x) == (Expr.forallE t' x')) = true
  · simp [defeqBody, hb, pure, Except.pure]
  · simp only [defeqBody, hb, ctorTargetFor_forallE]
    simp [defeqLazy, quickDefEq, hb, h, pure, Except.pure, bind, Except.bind]

theorem binderB_pair (env : Env) (g depth : Nat) (fvs : List ConLeche.Expr) (t₁ t₂ a c a' c' : ConLeche.Expr) :
    binderB env (g + 1) depth fvs t₁ (.forallE a c) t₂ (.forallE a' c') =
      ((t₁ == t₂ || convB env (g + 1) depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) &&
        binderB env g (depth + 1) (.fvar depth (t₂.instantiateList fvs) :: fvs) a c a' c') := by
  rw [binderB]

theorem binderB_zero (env : Env) (depth : Nat) (fvs : List ConLeche.Expr) (t₁ t₂ a c a' c' : ConLeche.Expr) :
    binderB env 0 depth fvs t₁ (.forallE a c) t₂ (.forallE a' c') = false := by
  rw [binderB]; simp

theorem binderB_other (env : Env) (f depth : Nat) (fvs : List ConLeche.Expr) (t₁ b₁ t₂ b₂ : ConLeche.Expr)
    (hp : ¬∃ a c a' c' : ConLeche.Expr, b₁ = .forallE a c ∧ b₂ = .forallE a' c') :
    binderB env f depth fvs t₁ b₁ t₂ b₂ =
      ((t₁ == t₂ || convB env f depth (t₁.instantiateList fvs) (t₂.instantiateList fvs)) &&
        convB env f (depth + 1) (b₁.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))
          (b₂.instantiateList (.fvar depth (t₂.instantiateList fvs) :: fvs))) := by
  rw [binderB]
  all_goals (cases f <;> cases b₁ <;> cases b₂ <;> first
    | rfl | exact (hp ⟨_, _, _, _, rfl, rfl⟩).elim
    | (intros; simp_all))

section Step
variable (eager : Bool) (env : Env)

/-- One telescope step: the loop's level comparisons and its opened bodies are `convB` leaves. -/
theorem binder_step (f : Nat)
    (hc : ∀ d a b, convB env f d a b = true → isDefEqCore .verified eager env d a b = .ok true)
    (hrec : ∀ g, f = g + 1 → ∀ F depth fvs t₁ b₁ t₂ b₂, g ≤ F →
      binderB env g depth fvs t₁ b₁ t₂ b₂ = true →
      defeqBinders .verified (pureFns .verified eager env) false F depth fvs t₁ b₁ t₂ b₂ = .ok true) :
    ∀ F depth fvs t₁ b₁ t₂ b₂, f ≤ F → binderB env f depth fvs t₁ b₁ t₂ b₂ = true →
      defeqBinders .verified (pureFns .verified eager env) false F depth fvs t₁ b₁ t₂ b₂ = .ok true := by
  intro F depth fvs t₁ b₁ t₂ b₂ hF h
  by_cases hp : ∃ a c a' c' : ConLeche.Expr, b₁ = .forallE a c ∧ b₂ = .forallE a' c'
  · obtain ⟨a, c, a', c', rfl, rfl⟩ := hp
    cases f with
    | zero => rw [binderB_zero] at h; exact absurd h (by simp)
    | succ g =>
      rw [binderB_pair] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hd, hrest⟩ := h
      have hdom : defeqDomain (pureFns .verified eager env) depth fvs t₁ t₂ (t₂.instantiateList fvs) = .ok true := by
        unfold defeqDomain
        by_cases hb : (t₁ == t₂) = true
        · simp [hb, pure, Except.pure]
        · simp only [hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hd ⊢
          exact hc _ _ _ hd
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      rw [defeqBinders]
      simp only [hdom, bind, Except.bind, pure, Except.pure, Expr.binderPair?]
      exact hrec g rfl F' (depth + 1) _ a c a' c' (by omega) hrest
  · rw [binderB_other env f depth fvs t₁ b₁ t₂ b₂ hp] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hd, hconv⟩ := h
    have hdom : defeqDomain (pureFns .verified eager env) depth fvs t₁ t₂ (t₂.instantiateList fvs) = .ok true := by
      unfold defeqDomain
      by_cases hb : (t₁ == t₂) = true
      · simp [hb, pure, Except.pure]
      · simp only [hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        exact hc _ _ _ hd
    have hnone : Expr.binderPair? false b₁ b₂ = none := by
      cases b₁ <;> cases b₂ <;> first | rfl | exact (hp ⟨_, _, _, _, rfl, rfl⟩).elim
    have := hc _ _ _ hconv
    rw [defeqBinders]
    simp only [hdom, bind, Except.bind, pure, Except.pure, hnone]
    cases F <;>
      simp [defeqBindersInner, show (pureFns .verified eager env).defeq (depth + 1) _ _ = .ok true from this,
        pure, Except.pure, bind, Except.bind]


theorem convB_pi (env : Env) (g d : Nat) (t x t' x' : ConLeche.Expr) :
    convB env (g + 1) d (.forallE t x) (.forallE t' x') =
      (((ConLeche.Expr.forallE t x) == (.forallE t' x') || cmpB env (.forallE t x) (.forallE t' x')) ||
        binderB env g d [] t x t' x') := by
  rw [convB]

theorem convB_flat (env : Env) (f d : Nat) (a b : ConLeche.Expr)
    (hp : ¬(∃ g t x t' x', f = g + 1 ∧ a = ConLeche.Expr.forallE t x ∧ b = ConLeche.Expr.forallE t' x')) :
    convB env f d a b = (a == b || cmpB env a b) := by
  rw [convB]
  all_goals (cases f <;> cases a <;> cases b <;> first
    | rfl | exact (hp ⟨_, _, _, _, _, rfl, rfl, rfl⟩).elim
    | (intros; simp_all))

theorem conv_binder_sound (env : Env) (eager : Bool) :
    ∀ f : Nat,
      (f ≤ bindersFuel →
        ∀ d a b, convB env f d a b = true → isDefEqCore .verified eager env d a b = .ok true) ∧
      (f ≤ bindersFuel → ∀ F depth fvs t₁ b₁ t₂ b₂, f ≤ F → binderB env f depth fvs t₁ b₁ t₂ b₂ = true →
        defeqBinders .verified (pureFns .verified eager env) false F depth fvs t₁ b₁ t₂ b₂ = .ok true) := by
  intro f
  induction f with
  | zero =>
    have hc : 0 ≤ bindersFuel → ∀ d a b, convB env 0 d a b = true →
        isDefEqCore .verified eager env d a b = .ok true := by
      intro _ d a b h
      rw [convB_flat env 0 d a b (by rintro ⟨g, _⟩; omega)] at h
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [eq_of_beq h]; exact isDefEqCore_refl _ _ _ _ _
      · exact termCmp_sound env d a b (cmpB_sound h d) eager
    refine ⟨hc, fun hle => ?_⟩
    exact binder_step eager env 0 (hc hle) (fun g hg => by omega)
  | succ g ih =>
    have hc : g + 1 ≤ bindersFuel → ∀ d a b, convB env (g + 1) d a b = true →
        isDefEqCore .verified eager env d a b = .ok true := by
      intro hle d a b h
      by_cases hp : ∃ t x t' x' : ConLeche.Expr, a = .forallE t x ∧ b = .forallE t' x'
      · obtain ⟨t, x, t', x', rfl, rfl⟩ := hp
        rw [convB_pi] at h
        simp only [Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · rw [eq_of_beq h]; exact isDefEqCore_refl _ _ _ _ _
        · exact termCmp_sound env d _ _ (cmpB_sound h d) eager
        · exact isDefEqCore_forall_of_binders .verified eager env d
            (ih.2 (by omega) bindersFuel d [] t x t' x' (by omega) h)
      · rw [convB_flat env (g + 1) d a b (by
          rintro ⟨g', t, x, t', x', _, rfl, rfl⟩; exact hp ⟨_, _, _, _, rfl, rfl⟩)] at h
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · rw [eq_of_beq h]; exact isDefEqCore_refl _ _ _ _ _
        · exact termCmp_sound env d a b (cmpB_sound h d) eager
    refine ⟨hc, fun hle => ?_⟩
    exact binder_step eager env (g + 1) (hc hle) (fun g' hg F depth fvs t₁ b₁ t₂ b₂ hF h => by
      cases hg; exact ih.2 (by omega) F depth fvs t₁ b₁ t₂ b₂ hF h)

/-- **The telescope certificate is sound**: `convB` accepting two terms makes the checker accept them,
at either eagerness, with no premise but the `WrapperDef` and rigid-shape lookups inside `cmpB`. -/
theorem convB_sound (env : Env) (eager : Bool) (f d : Nat) (a b : ConLeche.Expr)
    (hf : f ≤ bindersFuel) (h : convB env f d a b = true) :
    isDefEqCore .verified eager env d a b = .ok true :=
  (conv_binder_sound env eager f).1 hf d a b h

end Step

/-- `convB_sound` with the checker's telescope fuel written out, so any concrete fuel qualifies. -/
theorem convB_sound_of_le (env : Env) (eager : Bool) (f d : Nat) (a b : ConLeche.Expr)
    (hf : f ≤ 4611686018427387904) (h : convB env f d a b = true) :
    isDefEqCore .verified eager env d a b = .ok true :=
  convB_sound env eager f d a b (by rw [bindersFuel_eq]; exact hf) h

/-! ## A smoke test: domains and bodies related only through level comparison -/

example : convB Env.empty 8 0
    (.forallE (.sort (.succ .zero)) (.forallE (.sort (.succ .zero)) (.sort .zero)))
    (.forallE (.sort (.max .zero (.succ .zero))) (.forallE (.sort (.succ (.max .zero .zero))) (.sort .zero)))
    = true := by
  decide +kernel

end VLean.FamilySoundness.NestedBinderComparison
