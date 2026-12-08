import Proof.Families.NestedDefinitionNormalization

/-!
# Normalizing by a finite chain of stored-definition unfoldings

`DefinitionNormal` unfolds one stored definition. A field type may need several: the parser's
`LazyEncodable Json` is a stored definition whose body is another stored definition, and so on, ending
in a `∀`. `DefChain env d n e nf` is the positive certificate of a chain of `n` unfoldings with head
beta/zeta steps between, ending in a closed rigid `nf`:

* `stop`: `e` head-steps to `nf`, which is closed and rigid (`TRigid`);
* `delta`: `e` head-steps to a stored definition's spine `c.{us} args` (a stored definition at its level
  arity, not a `Nat` operation), and the unfolded body applied to the arguments continues the chain.

`whnf_chain` shows the checker's `whnf .verified eager env d e` returns `nf` at either eagerness when
`n + 1 ≤ whnfLoopFuel`: each `δ` consumes one iteration of `whnfLoop` and the stable `nf` one more. The
finite producer `chainNorm` head-reduces by beta/zeta, stops on a rigid result, and otherwise reads the
head's stored definition and recurses. No checker run is a certificate field.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedDefinitionChain
open ConLeche VLean.FamilySoundness.NestedAliasCompare VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedValueAliasComparison VLean.FamilySoundness.NestedValueAliasNormalization
  VLean.FamilySoundness.NestedDefinitionNormalization VLean.FamilySoundness.NestedHeadReduction
  VLean.FamilySoundness.NestedTermCertificate VLean.FamilySoundness.NestedTypedWalk
  VLean.Families.NestedLiteralWhnf

/-- **A finite chain of stored-definition unfoldings** ending in a closed rigid type; the index is the
number of unfoldings. -/
inductive DefChain (env : Env) (d : Nat) : Nat → ConLeche.Expr → ConLeche.Expr → Prop
  | stop {e nf : ConLeche.Expr} (steps : HeadSteps e nf) (rigid : TRigid env d nf) :
      DefChain env d 0 e nf
  | delta {n : Nat} {e h nf : ConLeche.Expr} (steps : HeadSteps e h) (c : Name)
      (us : List ConLeche.Level) (args : List ConLeche.Expr) (cv : ConstantVal) (value : ConLeche.Expr)
      (hint : ReducibilityHint) (hh : h = ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) args)
      (found : env.find? c = some (.defnInfo cv value hint)) (arity : us.length = cv.levelParams.length)
      (notOp : ¬ NatOpName c)
      (rest : DefChain env d n
        (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) args) nf) :
      DefChain env d (n + 1) e nf

/-- **The loop runs a chain**: with at least `n + 1` iterations of fuel, `whnfLoop` returns `nf`. -/
theorem whnfLoop_chain {env : Env} {d : Nat} (eager : Bool) {n : Nat} {e nf : ConLeche.Expr}
    (h : DefChain env d n e nf) :
    ∀ fuel, n + 1 ≤ fuel → whnfLoop (pureFns .verified eager env) env d fuel e = .ok nf := by
  induction h with
  | @stop e0 nf0 steps rigid =>
    intro fuel hf
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have e1 : (pureFns .verified eager env).whnfCore false d e0 = .ok nf0 := by
      show ConLeche.whnfCore .verified eager env d e0 false = _
      rw [steps.core .verified eager env d false]
      exact rigid.whnfCore eager false
    have hu := unfoldDefinition_none_of_not_unfoldable rigid.unfold
    show whnfStep (pureFns .verified eager env) env d (whnfLoop (pureFns .verified eager env) env d k) _ = _
    simp [whnfStep, e1, rigid.nat, hu, bind, Except.bind, pure, Except.pure]
  | @delta n e h nf steps c us args cv value hint hh found arity notOp rest ih =>
    intro fuel hf
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    subst hh
    have e1 : (pureFns .verified eager env).whnfCore false d e =
        .ok (ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) args) := by
      show ConLeche.whnfCore .verified eager env d e false = _
      rw [steps.core .verified eager env d false]
      exact HeadSpine.whnfCore (HeadSpine.mkAppN' .const args)
        (fun cv' mI rP isK rules hh => by rw [found] at hh; cases hh) d false
    have hun := unfoldDefinition_mkAppN (args := args) found arity
    show whnfStep (pureFns .verified eager env) env d (whnfLoop (pureFns .verified eager env) env d k) e = _
    simp only [whnfStep, e1, reduceNat_notOp notOp, hun, bind, Except.bind, pure, Except.pure]
    exact ih k (by omega)


/-- **The checker's `whnf` returns a chain's rigid result**, at either eagerness, when the chain's
length is within the loop's fuel. -/
theorem whnf_chain {env : Env} {d : Nat} (eager : Bool) {n : Nat} {e nf : ConLeche.Expr}
    (h : DefChain env d n e nf) (fuel : n + 1 ≤ whnfLoopFuel) :
    ConLeche.whnf .verified eager env d e = .ok nf := by
  rw [whnf_unfold]
  exact whnfLoop_chain eager h whnfLoopFuel fuel

/-- **A chain normalization**: some chain within the loop's fuel. -/
def ChainNormal : Normalization := fun env d e nf =>
  ∃ n, n + 1 ≤ whnfLoopFuel ∧ DefChain env d n e nf

/-- **The union with the one-step judgments.** -/
def ChainDefNormal : Normalization := fun env d e nf =>
  DefNormal env d e nf ∨ ChainNormal env d e nf

/-- **The judgment is run by the checker's `whnf`** (the `NormalizationRun` interface). -/
theorem chainDefNormal_run : NormalizationRun ChainDefNormal := by
  intro env d e nf h
  rcases h with h | ⟨n, hn, hc⟩
  · exact defNormal_run env d e nf h
  · exact whnf_chain false hc hn

theorem chainDefNormal_run_eager {env : Env} {d : Nat} {e nf : ConLeche.Expr}
    (h : ChainDefNormal env d e nf) (eager : Bool) : ConLeche.whnf .verified eager env d e = .ok nf := by
  rcases h with h | ⟨n, hn, hc⟩
  · exact defNormal_run_eager h eager
  · exact whnf_chain eager hc hn

/-! ## The finite producer -/

/-- Head beta/zeta reduction, without an inert check: the term reached has no head redex. -/
def headReduce : Nat → ConLeche.Expr → Option ConLeche.Expr
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .letE _ v b => headReduce fuel (b.instantiate1 v)
    | .app f a =>
      match headReduce fuel f with
      | none => none
      | some (.lam _ body) => headReduce fuel (body.instantiate1 a)
      | some f' => some (.app f' a)
    | _ => some e

theorem headReduce_sound : ∀ (fuel : Nat) (e h : ConLeche.Expr), headReduce fuel e = some h →
    HeadSteps e h
  | 0, e, h, hh => by simp [headReduce] at hh
  | fuel + 1, e, h, hh => by
    cases e with
    | letE ty v b =>
      simp only [headReduce] at hh
      exact .trans (.zeta ty v b) (headReduce_sound fuel _ h hh)
    | app f a =>
      simp only [headReduce] at hh
      cases hf : headReduce fuel f with
      | none => simp [hf] at hh
      | some f' =>
        have ihf := headReduce_sound fuel f f' hf
        rw [hf] at hh
        cases f' with
        | lam ty body =>
          simp only at hh
          exact .trans (.app ihf a) (.trans (.beta ty body a) (headReduce_sound fuel _ h hh))
        | _ =>
          simp only at hh
          obtain rfl := Option.some.inj hh
          exact .app ihf a
    | sort _ | forallE _ _ | lam _ _ | lit _ | fvar _ _ | const _ _ | bvar _ | proj _ _ _ =>
      simp only [headReduce] at hh
      obtain rfl := Option.some.inj hh
      exact .refl _

/-- **The chain producer**: head-reduce; stop on a rigid result; otherwise read the head's stored
definition and continue on its unfolded application. -/
def chainNorm (env : Env) : Nat → ConLeche.Expr → Option ConLeche.Expr
  | 0, _ => none
  | fuel + 1, e =>
    match headReduce fuel e with
    | none => none
    | some h =>
      if rigidB env h then some h else
      match h.getAppFn with
      | .const c us =>
        match env.find? c with
        | some (.defnInfo cv value _) =>
          if us.length = cv.levelParams.length ∧ ¬ NatOpName c then
            chainNorm env fuel (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) h.getAppArgs)
          else none
        | _ => none
      | _ => none

theorem chainNorm_sound {env : Env} (d : Nat) :
    ∀ (fuel : Nat) (e nf : ConLeche.Expr), chainNorm env fuel e = some nf →
      ∃ n, n ≤ fuel ∧ DefChain env d n e nf
  | 0, e, nf, h => by simp [chainNorm] at h
  | fuel + 1, e, nf, h => by
    unfold chainNorm at h
    cases hr : headReduce fuel e with
    | none => rw [hr] at h; simp at h
    | some hd =>
      rw [hr] at h
      simp only at h
      have steps := headReduce_sound fuel e hd hr
      by_cases hrig : rigidB env hd = true
      · rw [if_pos hrig] at h
        have := Option.some.inj h
        subst this
        exact ⟨0, Nat.zero_le _, .stop steps (rigidB_sound hrig d)⟩
      · rw [if_neg hrig] at h
        cases hf : hd.getAppFn with
        | const c us =>
          rw [hf] at h
          simp only at h
          cases hc : env.find? c with
          | none => simp [hc] at h
          | some ci =>
            cases ci with
            | defnInfo cv value hint =>
              simp only [hc] at h
              split at h
              · rename_i hg
                obtain ⟨n, hn, rest⟩ := chainNorm_sound d fuel _ nf h
                have he : hd = ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) hd.getAppArgs := by
                  have := ConLeche.Expr.mkAppN_getApp hd
                  rw [hf] at this
                  exact this.symm
                exact ⟨n + 1, by omega, .delta steps c us hd.getAppArgs cv value hint he hc hg.1 hg.2 rest⟩
              · simp at h
            | _ => simp [hc] at h
        | _ => rw [hf] at h; simp at h

theorem chainDefNormal_of_chainNorm {env : Env} {fuel : Nat} {e nf : ConLeche.Expr} (d : Nat)
    (hf : fuel + 1 ≤ whnfLoopFuel) (h : chainNorm env fuel e = some nf) : ChainDefNormal env d e nf := by
  obtain ⟨n, hn, hc⟩ := chainNorm_sound d fuel e nf h
  exact Or.inr ⟨n, by omega, hc⟩


/-! ## A smoke test: a chain of three definitions ending in a `∀` -/

private def sR : ConLeche.Name := .str .anonymous "R"
private def sJ : ConLeche.Name := .str .anonymous "J"
private def sA : ConLeche.Name := .str .anonymous "A"
private def sB : ConLeche.Name := .str .anonymous "B"
private def sC : ConLeche.Name := .str .anonymous "C"

private def smokeEnv : Env :=
  ⟨[.indInfo ⟨sR, [], .sort (.succ .zero)⟩ {},
    .indInfo ⟨sJ, [], .sort (.succ .zero)⟩ {},
    .defnInfo ⟨sC, [], .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩
      (.lam (.sort (.succ .zero)) (.forallE (.const sR []) (.bvar 1))) .abbrev,
    .defnInfo ⟨sB, [], .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩
      (.lam (.sort (.succ .zero)) (.app (.const sC []) (.bvar 0))) .abbrev,
    .defnInfo ⟨sA, [], .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩
      (.lam (.sort (.succ .zero)) (.app (.const sB []) (.bvar 0))) .abbrev], []⟩

example : chainNorm smokeEnv 16 (.app (.const sA []) (.const sJ [])) =
    some (.forallE (.const sR []) (.const sJ [])) := by decide +kernel

end VLean.FamilySoundness.NestedDefinitionChain
