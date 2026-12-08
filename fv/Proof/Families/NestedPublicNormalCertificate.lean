import Spec.Rules.Families.NestedPublicNormalization
import Proof.Families.NestedDecodeView
import Proof.Families.NestedDefinitionChain

/-!
# The finite numeric normalization producer of the public rule

* `headSteps_toReduction`: the proof-side head steps are the Spec `HeadReduction`.
* `headNormAt stage view ps fuel e`: head-reduce (beta, zeta, under spines) and accept an inert
  result (`encodedInertB`); `headNormAt_sound` gives `HeadNormalAt stage ps e nf`.
* `chainNormAt`: head-reduce, stop on a rigid result (`encodedRigidB`), otherwise read the head's
  stored definition at its level arity from the view, instantiate its body with the head's levels and
  continue on the body applied to the arguments. No native `Nat` guard is consulted; the view's
  lookup and the stage's fixed columns are the only reads. `chainNormAt_sound` gives a
  `DefinitionPath` of at most `fuel` unfoldings.
* `normAt`: the bounded normalization (`fuel ≤ normalizationLimit`): the head-only producer, else the
  chain producer; `normAt_sound` gives `NormalAt`.

All soundness theorems assume the view is a source view of the stage's source environment, which
supplies the type fact of every constant the readings look up. No `whnf`, `inferType` or `isDefEq` is
called and no checker verdict is a premise.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicNormalCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck VLean.CoreSoundness
  VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedDefinitionChain
  VLean.FamilySoundness.NestedSourceView

theorem headSteps_toReduction {e nf : ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedHeadReduction.HeadSteps e nf) : HeadReduction e nf := by
  induction h with
  | refl e => exact .refl e
  | beta ty body a => exact .beta ty body a
  | zeta ty v body => exact .zeta ty v body
  | app _ a ih => exact .app ih a
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-! ## Head normalization -/

def headNormAt (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (fuel : Nat)
    (e : ConLeche.Expr) : Option ConLeche.Expr :=
  match headReduce fuel e with
  | some nf => if encodedInertB stage view ps nf then some nf else none
  | none => none

theorem headNormAt_sound {stage : Context} {view : ConLeche.Env}
    (hv : SourceView stage.1 indexNames view) {ps : List ConLeche.Name} {fuel : Nat}
    {e nf : ConLeche.Expr} (h : headNormAt stage view ps fuel e = some nf) :
    HeadNormalAt stage ps e nf := by
  unfold headNormAt at h
  cases hr : headReduce fuel e with
  | none => simp [hr] at h
  | some hd =>
    rw [hr] at h
    simp only at h
    by_cases hi : encodedInertB stage view ps hd = true
    · rw [if_pos hi] at h
      obtain rfl := Option.some.inj h
      exact ⟨headSteps_toReduction (headReduce_sound fuel e hd hr), encodedInertB_sound hv hi⟩
    · rw [if_neg hi] at h; simp at h

/-! ## Chains of stored definitions -/

def chainNormAt (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) :
    Nat → ConLeche.Expr → Option ConLeche.Expr
  | 0, _ => none
  | fuel + 1, e =>
    match headReduce fuel e with
    | none => none
    | some h =>
      if encodedRigidB stage view ps h then some h else
      match h.getAppFn with
      | .const c us =>
        match view.find? c with
        | some (.defnInfo cv value _) =>
          if us.length = cv.levelParams.length then
            chainNormAt stage view ps fuel
              (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) h.getAppArgs)
          else none
        | _ => none
      | _ => none

theorem chainNormAt_sound {stage : Context} {view : ConLeche.Env}
    (hv : SourceView stage.1 indexNames view) {ps : List ConLeche.Name} :
    ∀ (fuel : Nat) (e nf : ConLeche.Expr), chainNormAt stage view ps fuel e = some nf →
      ∃ n, n ≤ fuel ∧ DefinitionPath stage ps view n e nf
  | 0, e, nf, h => by simp [chainNormAt] at h
  | fuel + 1, e, nf, h => by
    unfold chainNormAt at h
    cases hr : headReduce fuel e with
    | none => rw [hr] at h; simp at h
    | some hd =>
      rw [hr] at h
      simp only at h
      have steps := headSteps_toReduction (headReduce_sound fuel e hd hr)
      by_cases hrig : encodedRigidB stage view ps hd = true
      · rw [if_pos hrig] at h
        obtain rfl := Option.some.inj h
        exact ⟨0, Nat.zero_le _, .stop steps (encodedRigidB_sound hv hrig)⟩
      · rw [if_neg hrig] at h
        cases hf : hd.getAppFn with
        | const c us =>
          rw [hf] at h
          simp only at h
          cases hc : view.find? c with
          | none => simp [hc] at h
          | some ci =>
            cases ci with
            | defnInfo cv value hint =>
              simp only [hc] at h
              split at h
              · rename_i hg
                obtain ⟨n, hn, rest⟩ := chainNormAt_sound hv fuel _ nf h
                have he : hd = ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) hd.getAppArgs := by
                  have := ConLeche.Expr.mkAppN_getApp hd
                  rw [hf] at this
                  exact this.symm
                exact ⟨n + 1, by omega, .delta steps c us hd.getAppArgs cv value hint he hc hg rest⟩
              · simp at h
            | _ => simp [hc] at h
        | _ => rw [hf] at h; simp at h

/-! ## The bounded normalization -/

/-- **The bounded normalization producer**: the head-only one, else the definition chain, both
within `normalizationLimit`. -/
def normAt (stage : Context) (view : ConLeche.Env) (ps : List ConLeche.Name) (fuel : Nat)
    (e : ConLeche.Expr) : Option ConLeche.Expr :=
  if fuel ≤ normalizationLimit then
    match headNormAt stage view ps fuel e with
    | some nf => some nf
    | none => chainNormAt stage view ps fuel e
  else none

theorem normAt_sound {stage : Context} {view : ConLeche.Env}
    (hv : SourceView stage.1 indexNames view) {ps : List ConLeche.Name} {fuel : Nat}
    {e nf : ConLeche.Expr} (h : normAt stage view ps fuel e = some nf) :
    NormalAt stage ps view e nf := by
  unfold normAt at h
  by_cases hl : fuel ≤ normalizationLimit
  · rw [if_pos hl] at h
    cases hh : headNormAt stage view ps fuel e with
    | some nf' =>
      rw [hh] at h
      obtain rfl := Option.some.inj h
      exact Or.inl (headNormAt_sound hv hh)
    | none =>
      rw [hh] at h
      obtain ⟨n, hn, hp⟩ := chainNormAt_sound hv fuel e nf h
      exact Or.inr ⟨n, by omega, hp⟩
  · rw [if_neg hl] at h; simp at h

end VLean.FamilySoundness.NestedPublicNormalCertificate
