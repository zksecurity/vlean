import Proof.Families.NestedValueAliasComparison

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedWrapperAliasComparison
open ConLeche VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedValueAliasComparison VLean.FamilySoundness.NestedAliasCompare
  VLean.FamilySoundness.NestedExtendedComparison VLean.FamilySoundness.NestedHeadReduction

section
variable {env : Env} {c u C : Name} {S T : ConLeche.Expr} {d : Nat}
  (wd : WrapperDef env c u S) (vd : ValueAliasDef env C T)
  (ℓ : ConLeche.Level) (x : ConLeche.Expr) (eager : Bool) (hT : TRigid env d T)

include wd vd in
theorem wrapper_ne_alias_name : c ≠ C := by
  intro h
  subst C
  obtain ⟨cv, hint, a, b, v, hc, hp, ht⟩ := wd.stored
  obtain ⟨cv', hint', s, hc', hp', ht'⟩ := vd.stored
  rw [hc] at hc'
  cases hc'
  simp_all

include wd hT in
theorem rigid_ne_wrapper_alias : (T == wrap c ℓ (.const C []) x) = false := by
  have h : T ≠ wrap c ℓ (.const C []) x := by
    intro eq
    have hw := wd.unfoldable ℓ (.const C []) x
    rw [← eq, hT.unfold] at hw
    contradiction
  simpa using h

include wd hT in
theorem quick_rigid_wrapper_alias :
    quickDefEq .verified (pureFns .verified eager env) d T (wrap c ℓ (.const C []) x) = .ok none ∧
    quickDefEq .verified (pureFns .verified eager env) d (wrap c ℓ (.const C []) x) T = .ok none := by
  have h := rigid_ne_wrapper_alias (C := C) wd ℓ x hT
  have h' : (wrap c ℓ (.const C []) x == T) = false := by
    simp only [beq_eq_false_iff_ne] at h ⊢
    exact Ne.symm h
  constructor <;> unfold quickDefEq
  · rw [if_neg (by simp [h])]; cases T <;> simp [wrap, pure, Except.pure]
  · rw [if_neg (by simp [h'])]; cases T <;> simp [wrap, pure, Except.pure]

include wd vd hT in
theorem lazyDelta_wrapperAlias (n : Nat) :
    lazyDeltaReduction .verified eager (pureFns .verified eager env) env d (n + 3)
      (.const C []) (wrap c ℓ (.const C []) x) = .ok (.verdict true) ∧
    lazyDeltaReduction .verified eager (pureFns .verified eager env) env d (n + 3)
      (wrap c ℓ (.const C []) x) (.const C []) = .ok (.verdict true) := by
  let A : ConLeche.Expr := .const C []
  have hAc : A.looseBVarsBounded 0 = true := rfl
  obtain ⟨w, hw, hs⟩ := wd.unfold ℓ A x hAc
  have hwc : (pureFns .verified eager env).whnfCore true d w = .ok A := by
    show ConLeche.whnfCore .verified eager env d w true = .ok A
    rw [hs.core .verified eager env d true]
    exact whnfCore_const_e eager env d C []
  have htc : (pureFns .verified eager env).whnfCore true d T = .ok T := hT.whnfCore eager true
  have hne := vd.ne hT
  obtain ⟨q1, q2⟩ := quickDefEq_value .verified (pureFns .verified eager env) d C T hne
  obtain ⟨q3, q4⟩ := quick_rigid_wrapper_alias (C := C) wd ℓ x eager hT
  have hn := wrapper_ne_alias_name wd vd
  have ow := wd.unfoldable ℓ A x
  have oa := vd.unfoldable
  have ov := vd.unfold
  have on := vd.notZero
  have ot := hT.unfold
  have hc : sameConstHeads (.const C []) (wrap c ℓ A x) = false := by
    simp [sameConstHeads, wrap, ConLeche.Expr.getAppFn, hn, Ne.symm hn]
  have hc' : sameConstHeads (wrap c ℓ A x) (.const C []) = false := by
    simp [sameConstHeads, wrap, ConLeche.Expr.getAppFn, hn, Ne.symm hn]
  have o1 : defeqOffset (pureFns .verified eager env) d (.const C []) (wrap c ℓ A x) = .ok none := by
    simp [defeqOffset, wrap, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?, pure, Except.pure]
  have o2 : defeqOffset (pureFns .verified eager env) d (wrap c ℓ A x) (.const C []) = .ok none := by
    simp [defeqOffset, wrap, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?, pure, Except.pure]
  obtain ⟨o3, o4⟩ := defeqOffset_value (N := C) (pureFns .verified eager env) hT on
  have o5 : defeqOffset (pureFns .verified eager env) d T (wrap c ℓ A x) = .ok none := by
    simp [defeqOffset, wrap, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?, hT.zero, hT.lit, hT.pred, pure, Except.pure]
  have o6 : defeqOffset (pureFns .verified eager env) d (wrap c ℓ A x) T = .ok none := by
    simp [defeqOffset, wrap, ConLeche.Expr.isNatZero, ConLeche.Expr.isLit, ConLeche.Expr.natPred?, hT.zero, hT.lit, hT.pred, pure, Except.pure]
  have hqA : quickDefEq .verified (pureFns .verified eager env) d (.const C []) (.const C []) = .ok (some true) := by
    simp [quickDefEq, pure, Except.pure]
  have hqT : quickDefEq .verified (pureFns .verified eager env) d T T = .ok (some true) := by
    simp [quickDefEq, pure, Except.pure]
  have pA : (ConLeche.Expr.const C []).headIsProj = false := rfl
  have pW : (wrap c ℓ A x).headIsProj = false := rfl
  dsimp [A] at *
  cases h1 : (headHint env (.const C [])).lt (headHint env (wrap c ℓ (.const C []) x)) <;>
  cases h2 : (headHint env (wrap c ℓ (.const C []) x)).lt (headHint env (.const C [])) <;>
  constructor <;>
    simp [lazyDeltaReduction, lazyDeltaStep, o1, o2, o3, o4, o5, o6,
      reduceNat_const, reduceNat_wrap, hT.nat, oa, ow, ot, tryUnfoldProjApp,
      pA, pW, hT.proj,
      ov, hw, hwc, htc, deltaQuick, q1, q2, q3, q4, hqA, hqT, hc, hc', h1, h2,
      bind, Except.bind, pure, Except.pure]

include wd vd hT in
theorem isDefEqCore_wrapperAlias :
    isDefEqCore .verified eager env d (.const C []) (wrap c ℓ (.const C []) x) = .ok true ∧
    isDefEqCore .verified eager env d (wrap c ℓ (.const C []) x) (.const C []) = .ok true := by
  have wa : (pureFns .verified eager env).whnfCore true d (.const C []) = .ok (.const C []) :=
    whnfCore_const_e eager env d C []
  have ww : (pureFns .verified eager env).whnfCore true d (wrap c ℓ (.const C []) x) = .ok (wrap c ℓ (.const C []) x) := by
    obtain ⟨cv, hint, a, b, v, hc, hp, ht⟩ := wd.stored
    exact HeadSpine.whnfCore (.app (.app .const _) _) (fun cv mi rp k rules hh => by rw [hc] at hh; cases hh) d true
  obtain ⟨q1, q2⟩ := quickDefEq_wrap .verified (pureFns .verified eager env) d c ℓ (.const C []) x
  have hf : defeqLoopFuel = 4611686018427387901 + 3 := by unfold defeqLoopFuel; rfl
  have hd := lazyDelta_wrapperAlias wd vd ℓ x eager hT 4611686018427387901
  rw [← hf] at hd
  rw [isDefEqCore_unfold, isDefEqCore_unfold]
  exact ⟨defeqBody_chain .verified eager _ env d (T_ne_wrap c ℓ (.const C []) x)
      (ctorTargetFor_wrap wd ℓ x eager _) (ctorTargetFor_valueName vd eager _) q1
      (by simp [propIrrel, vd.notProof, pure, Except.pure]) wa ww hd.1,
    defeqBody_chain .verified eager _ env d (wrap_ne_T c ℓ (.const C []) x)
      (ctorTargetFor_valueName vd eager _) (ctorTargetFor_wrap wd ℓ x eager _) q2
      (by simp [propIrrel, vd.notProof, pure, Except.pure]) ww wa hd.2⟩
end
end VLean.FamilySoundness.NestedWrapperAliasComparison
