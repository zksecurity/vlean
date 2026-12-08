import Proof.Families.NestedValueAliasNormalization

/-!
# Normalizing a stored definition application by one unfolding

A field type may be an application of a stored definition whose single `δ` step, followed by head
beta/zeta steps, reaches a closed rigid type: the parser's `LazyEncodable Json` (a one-argument
definition whose body is a `∀`), `autoParam T x` (a wrapper, beta after the unfolding), a nullary alias.
`DefinitionNormal env d e nf` is the positive certificate: `e` is a stored definition's head applied to
arguments, at the right level arity, not one of the `Nat` operations `reduceNat` fires on; the
unfolded body applied to the arguments head-steps (`HeadSteps`) to `nf`, which is closed and rigid
(`TRigid`). `whnf_definition` shows the checker's `whnf .verified eager env d` returns `nf`, at either
eagerness, by unrolling `whnfStep` once: the input is `whnfCore`-stable (a spine of a non-recursor
constant), `reduceNat` does not fire, the stored definition unfolds, and the unfolded term `whnfCore`s
to the rigid `nf`, where the loop stops. `headNormD` is the finite producer. No checker run is a
certificate field.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedDefinitionNormalization
open ConLeche VLean.FamilySoundness.NestedAliasCompare VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedValueAliasComparison VLean.FamilySoundness.NestedValueAliasNormalization
  VLean.FamilySoundness.NestedHeadReduction VLean.FamilySoundness.NestedTermCertificate
  VLean.FamilySoundness.NestedTypedWalk VLean.Families.NestedLiteralWhnf

theorem HeadSpine.mkAppN' {c : Name} {us : List ConLeche.Level} {f : ConLeche.Expr} (h : HeadSpine c us f) :
    ∀ args : List ConLeche.Expr, HeadSpine c us (ConLeche.Expr.mkAppN f args)
  | [] => h
  | a :: as => HeadSpine.mkAppN' (.app h a) as

theorem mkAppN_snoc (f : ConLeche.Expr) (xs : List ConLeche.Expr) (y : ConLeche.Expr) :
    ConLeche.Expr.mkAppN f (xs ++ [y]) = .app (ConLeche.Expr.mkAppN f xs) y := by
  induction xs generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem mkAppN_cons_app (f : ConLeche.Expr) (w : ConLeche.Expr) (ws : List ConLeche.Expr) :
    ∃ g h, ConLeche.Expr.mkAppN f (w :: ws) = .app g h := by
  obtain ⟨ys, y, hy⟩ := List.eq_nil_or_concat (w :: ws) |>.resolve_left (by simp)
  exact ⟨_, _, by rw [hy, List.concat_eq_append, mkAppN_snoc]⟩

/-- **A spine of a constant that is not a `Nat` operation is not reduced by `reduceNat`.** -/
theorem reduceNat_notOp {c : Name} (hc : ¬ NatOpName c) (r : CoreFns) (env : Env) (d : Nat)
    (us : List ConLeche.Level) (args : List ConLeche.Expr) :
    reduceNat r env d (ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) args) = .ok none := by
  have hs : c ≠ natSuccName := fun h => hc (Or.inl h)
  have hops : ¬ (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨ c = natPowName ∨ c = natBeqName ∨
      c = natBleName ∨ c = natDivName ∨ c = natModName ∨ c = natGcdName ∨ c = natLandName ∨
      c = natLorName ∨ c = natXorName ∨ c = natShiftLeftName ∨ c = natShiftRightName) :=
    fun h => hc (Or.inr h)
  rcases List.eq_nil_or_concat args with rfl | ⟨ys, y, rfl⟩
  · simp [ConLeche.reduceNat, ConLeche.Expr.mkAppN, pure, Except.pure]
  · rw [List.concat_eq_append, mkAppN_snoc]
    rcases List.eq_nil_or_concat ys with rfl | ⟨zs, z, rfl⟩
    · cases us <;> simp [ConLeche.reduceNat, ConLeche.Expr.mkAppN, hs, pure, Except.pure]
    · rw [List.concat_eq_append, mkAppN_snoc]
      cases zs with
      | nil => cases us <;> simp [ConLeche.reduceNat, ConLeche.Expr.mkAppN, hops, pure, Except.pure]
      | cons w ws =>
        obtain ⟨g, h, hgh⟩ := mkAppN_cons_app (ConLeche.Expr.const c us) w ws
        rw [hgh]
        cases g <;> simp [ConLeche.reduceNat, pure, Except.pure]


/-! ## The certificate and the checker's `whnf` -/

/-- **One stored-definition unfolding to a closed rigid type**: `e` is `c.{us} args` with `c` stored as
a definition at the right level arity and not a `Nat` operation, the unfolded body applied to the
arguments head-steps to `nf`, and `nf` is closed and rigid. -/
def DefinitionNormal (env : Env) (d : Nat) (e nf : ConLeche.Expr) : Prop :=
  ∃ (c : Name) (us : List ConLeche.Level) (args : List ConLeche.Expr) (cv : ConstantVal)
    (value : ConLeche.Expr) (hint : ReducibilityHint),
    e = ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) args ∧
    env.find? c = some (.defnInfo cv value hint) ∧ us.length = cv.levelParams.length ∧
    ¬ NatOpName c ∧
    HeadSteps (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) args) nf ∧
    TRigid env d nf

theorem unfoldDefinition_mkAppN {env : Env} {c : Name} {us : List ConLeche.Level}
    {args : List ConLeche.Expr} {cv : ConstantVal} {value : ConLeche.Expr} {hint : ReducibilityHint}
    (hc : env.find? c = some (.defnInfo cv value hint)) (hl : us.length = cv.levelParams.length) :
    unfoldDefinition env (ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) args) =
      some (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) args) := by
  unfold unfoldDefinition
  rw [ConLeche.Expr.getAppFn_mkAppN]
  simp only [ConLeche.Expr.getAppFn, hc, hl, ite_true]
  rw [ConLeche.Expr.getAppArgs_mkAppN]
  simp [ConLeche.Expr.getAppArgs]

section Whnf
variable {env : Env} {d : Nat} {e nf : ConLeche.Expr} (h : DefinitionNormal env d e nf) (eager : Bool)

include h in
/-- **A stored definition application normalizes to its rigid unfolding**: the checker's `whnf`
unfolds the definition once, and the head steps land on a rigid type, where the loop stops. -/
theorem whnf_definition : ConLeche.whnf .verified eager env d e = .ok nf := by
  obtain ⟨c, us, args, cv, value, hint, rfl, hc, hl, hn, hs, hT⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, whnfLoopFuel = k + 2 := ⟨4611686018427387902, by unfold whnfLoopFuel; rfl⟩
  have e1 : (pureFns .verified eager env).whnfCore false d
      (ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) args) =
      .ok (ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) args) :=
    HeadSpine.whnfCore (HeadSpine.mkAppN' .const args)
      (fun cv' mI rP isK rules h => by rw [hc] at h; cases h) d false
  have e2 : (pureFns .verified eager env).whnfCore false d
      (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) args) = .ok nf := by
    show ConLeche.whnfCore .verified eager env d _ false = .ok nf
    rw [hs.core .verified eager env d false]
    exact hT.whnfCore eager false
  have hu := unfoldDefinition_none_of_not_unfoldable hT.unfold
  have hun := unfoldDefinition_mkAppN (args := args) hc hl
  rw [whnf_unfold]
  show whnfLoop (pureFns .verified eager env) env d whnfLoopFuel _ = _
  rw [hk]
  show whnfStep (pureFns .verified eager env) env d (whnfLoop (pureFns .verified eager env) env d (k + 1))
    _ = _
  have second : whnfLoop (pureFns .verified eager env) env d (k + 1)
      (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) args) = .ok nf := by
    show whnfStep (pureFns .verified eager env) env d (whnfLoop (pureFns .verified eager env) env d k) _ = _
    simp [whnfStep, e2, hT.nat, hu, bind, Except.bind, pure, Except.pure]
  simp [whnfStep, e1, reduceNat_notOp hn, hun, second, bind, Except.bind, pure, Except.pure]

end Whnf

/-! ## The normalization judgment and its interface -/

/-- **Normalization with one stored-definition unfolding**: head beta/zeta, a nullary value alias, or
one stored-definition unfolding followed by head steps to a rigid type. -/
def DefNormal : Normalization := fun env d e nf => ValueNormal env d e nf ∨ DefinitionNormal env d e nf

/-- **The judgment is run by the checker's `whnf`**, the interface `NormalizationRun` asks. -/
theorem defNormal_run : NormalizationRun DefNormal := by
  intro env d e nf h
  rcases h with h | h
  · exact valueNormal_run env d e nf h
  · exact whnf_definition h false

theorem defNormal_run_eager {env : Env} {d : Nat} {e nf : ConLeche.Expr} (h : DefNormal env d e nf)
    (eager : Bool) : ConLeche.whnf .verified eager env d e = .ok nf := by
  rcases h with h | h
  · exact valueNormal_run_eager h eager
  · exact whnf_definition h eager

theorem ValueNormal.toDef {env : Env} {d : Nat} {e nf : ConLeche.Expr} (h : ValueNormal env d e nf) :
    DefNormal env d e nf := Or.inl h

/-! ## The finite producer -/

instance natOpNameDecidable (c : Name) : Decidable (NatOpName c) := by
  unfold NatOpName; infer_instance

/-- The finite producer of `DefinitionNormal`: read the head's stored definition, unfold once, head-
normalize the unfolded application, and check the result rigid. -/
def headNormD (env : Env) (fuel : Nat) (e : ConLeche.Expr) : Option ConLeche.Expr :=
  match e.getAppFn with
  | .const c us =>
    match env.find? c with
    | some (.defnInfo cv value _) =>
      if us.length = cv.levelParams.length ∧ ¬ NatOpName c then
        match headNorm env fuel
            (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) e.getAppArgs) with
        | some nf => if rigidB env nf then some nf else none
        | none => none
      else none
    | _ => none
  | _ => none


theorem headNormD_sound {env : Env} {fuel : Nat} {e nf : ConLeche.Expr} (d : Nat)
    (h : headNormD env fuel e = some nf) : DefinitionNormal env d e nf := by
  unfold headNormD at h
  cases hf : e.getAppFn with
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
          cases hh : headNorm env fuel
              (ConLeche.Expr.mkAppN (value.instantiateLevelParams cv.levelParams us) e.getAppArgs) with
          | none => rw [hh] at h; simp at h
          | some nf' =>
            rw [hh] at h
            simp only at h
            split at h
            · rename_i hr
              have := Option.some.inj h
              subst this
              have he : e = ConLeche.Expr.mkAppN (ConLeche.Expr.const c us) e.getAppArgs := by
                have := ConLeche.Expr.mkAppN_getApp e
                rw [hf] at this
                exact this.symm
              exact ⟨c, us, e.getAppArgs, cv, value, hint, he, hc, hg.1, hg.2,
                (headNorm_sound _ _ _ hh).1, rigidB_sound hr d⟩
            · simp at h
        · simp at h
      | _ => simp [hc] at h
  | _ => rw [hf] at h; simp at h


/-! ## Smoke tests: a one-argument definition whose body is a `∀`, and a wrapper -/

private def sR : ConLeche.Name := .str .anonymous "R"
private def sJ : ConLeche.Name := .str .anonymous "J"
private def sEnc : ConLeche.Name := .str .anonymous "Enc"
private def sAuto : ConLeche.Name := .str .anonymous "autoParam"
private def sU : ConLeche.Name := .str .anonymous "u"

private def smokeEnv : Env :=
  ⟨[.indInfo ⟨sR, [], .sort (.succ .zero)⟩ {},
    .indInfo ⟨sJ, [], .sort (.succ .zero)⟩ {},
    .defnInfo ⟨sEnc, [], .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩
      (.lam (.sort (.succ .zero)) (.forallE (.const sR []) (.bvar 1))) .abbrev,
    .defnInfo ⟨sAuto, [sU], .forallE (.sort (.param sU)) (.forallE (.const sR []) (.sort (.param sU)))⟩
      (.lam (.sort (.param sU)) (.lam (.const sR []) (.bvar 1))) .abbrev], []⟩

example : headNormD smokeEnv 8 (.app (.const sEnc []) (.const sJ [])) =
    some (.forallE (.const sR []) (.const sJ [])) := by decide +kernel

example : headNormD smokeEnv 8
    (.app (.app (.const sAuto [.succ .zero]) (.const sJ [])) (.const sR [])) = some (.const sJ []) := by
  decide +kernel

end VLean.FamilySoundness.NestedDefinitionNormalization
