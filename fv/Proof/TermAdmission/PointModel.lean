import Spec.Rules.PointDeclarations
import Proof.TermAdmission.Formation
import Proof.TermAdmission.CheckedReferences
import ConLeche.Model.Inductives.BlockFormers

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness AdmissionSoundness
open ConLeche.Model ConLeche.SetTheory ConLeche.Sem

private theorem levelsDefined (n : Names) (ps : List ConLeche.Name) (u : Level) (h : lpb u ≤ ps.length) :
    (level (declarationNames n ps) u).allParamsDefined ps = true := by
  induction u <;> simp_all [level, lpb, ConLeche.Level.allParamsDefined, Nat.max_le]
  case param i =>
    have hi : i < ps.length := by omega
    simp [declarationNames, List.getElem?_eq_getElem hi]

private theorem templateLevels (n : Names) (ps : List ConLeche.Name) (e : Expr) (h : exprLpb e ≤ ps.length) :
    (term (declarationNames n ps) id e).allLevelParamsDefined ps = true := by
  induction e <;> simp_all [term,exprLpb,ConLeche.Expr.allLevelParamsDefined,Nat.max_le,levelsDefined]
  case const c us =>
    intro u hu
    apply levelsDefined
    induction us with
    | nil => cases hu
    | cons x xs ih =>
      change max (lpb x) _ ≤ _ at h
      rcases List.mem_cons.mp hu with rfl | mem
      · exact (Nat.max_le.mp h).1
      · exact ih ((Nat.max_le.mp h).2) mem

private theorem bounds {n : Names} {ps : List ConLeche.Name} {e : Expr} (closed : Families.Closed ps.length e) :
    let t := term (declarationNames n ps) id e
    t.hasFvar = false ∧ t.looseBVarsBounded 0 = true ∧ t.allLevelParamsDefined ps = true := by
  obtain ⟨fv,lb,h⟩ := closed
  refine ⟨?_, ConLeche.Expr.looseBVarsBounded_iff.mpr (by rw [boundedTerm,lb]; exact Nat.le_refl _),
    templateLevels n ps e h⟩
  clear lb h
  induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]

def pointInfo (v : PointValue) (cv : ConLeche.ConstantVal) (body : ConLeche.Expr) : ConLeche.ConstantInfo :=
  match v with
  | .definition _ => .defnInfo cv body .abbrev
  | .theoremDecl _ => .thmInfo cv
  | _ => .axiomInfo cv

/-- Such a name can use the general constant installer. The dedicated basis
and primitive installers establish additional laws at the other names. -/
structure PointInstallName (name : ConLeche.Name) : Prop where
  literal : ConLeche.litGuardNames.contains name = false
  basis : ConLeche.reservedBasisNames.contains name = false
  reduction : name ∉ ConLeche.reduceOpNames
  primitive : name ∉ ConLeche.natOpNames
  division : name ∉ ConLeche.natDivModNames

theorem PointInstallName.numeric (i : Nat) : PointInstallName (.num .anonymous i) :=
  ⟨rfl,rfl,of_decide_eq_false rfl,of_decide_eq_false rfl,of_decide_eq_false rfl⟩

theorem PointInstallName.wrapper {n : ConLeche.Name}
    (h : n ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "autoParam",
      .str .anonymous "outParam", .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    PointInstallName n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide

theorem installPoint {V : Type _} [ConLeche.SetTheory V] {Γ after : Families.Context}
    {d : Point} {authentic : Point → Prop} (step : PointStep authentic Γ d after)
    (n : Names) (ps : List ConLeche.Name) (arity : ps.length = d.universes)
    (name : PointInstallName (n.constant d.index))
    {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 (declarationNames n ps) E)
    (fresh : E.find? (n.constant d.index) = none) (off : OffBase E m.M) (cover : LfpCover m [])
    (real : List Nat → V) (inhabits : d.value = .axiomDecl → ∀ vs, vs.length = ps.length →
      real vs ∈ˢ evalS m.M (ConLeche.Level.assign ps vs) (term (declarationNames n ps) id d.type)) :
    let tr := term (declarationNames n ps) id
    let cv : ConLeche.ConstantVal := ⟨n.constant d.index,ps,tr d.type⟩
    let b := d.value.body?.getD (.sort .zero)
    let E' := E.consC (pointInfo d.value cv (tr b))
    ∃ m' : EnvModel V E', AgreeOn E m.M m'.M ∧ OffBase E' m'.M ∧ LfpCover m' [] ∧
      m'.lfpBlocks = m.lfpBlocks ∧ ∀ vs, m'.M (n.constant d.index) vs =
        if d.value.body?.isSome then valueLeaf m'.M ps (tr b) vs else real vs := by
  cases step with
  | admit _ _ closed u sort body _ =>
    let tr := term (declarationNames n ps) id
    let b := d.value.body?.getD (.sort .zero)
    let cv : ConLeche.ConstantVal := ⟨n.constant d.index,ps,tr d.type⟩
    let c := pointInfo d.value cv (tr b)
    have val : c.toConstantVal = cv := by cases h : d.value <;> simp [c,pointInfo,h,ConLeche.ConstantInfo.toConstantVal]
    have cname : c.name = n.constant d.index := congrArg ConLeche.ConstantVal.name val
    have hc : E.find? c.name = none := cname ▸ fresh
    have chooseBody (h : d.value.body?.isSome) : d.value.body? = some b := by
      cases hb : d.value.body? <;> simp_all [b]
    have bc (h : d.value.body?.isSome) := (body b (chooseBody h)).1
    have typed : Typing Γ.1 Γ.2 d.type b d.value.body?.isSome := ⟨⟨_,u,sort.choose_spec⟩,
      fun h => (body b (chooseBody h)).2⟩
    have res := closedCheckResolves m ag.environment sort.choose_spec.1 closed.1
    have rb (h : d.value.body?.isSome) := closedCheckResolves m ag.environment
      (typed.body h).choose_spec.1 (bc h).1
    have sem := pointSemantics m ag typed closed.1 closed.2.1 (fun h => ⟨(bc h).1,(bc h).2.1⟩)
    let L : List Nat → V := if d.value.body?.isSome then valueLeaf m.M ps (tr b) else real
    have agree := agreeOn_MWith (M := m.M) L hc
    have form : ConstTy (MWith m.M c.name L) c := by
      apply constTyS_of_rows m hc
      · rw [val]; exact res
      · rw [val]; intro vs len
        refine ⟨(sem _).1,?_⟩
        by_cases h : d.value.body?.isSome = true
        · change L vs ∈ˢ evalS m.M (ConLeche.Level.assign ps vs) (tr d.type)
          rw [show L = valueLeaf m.M ps (tr b) from ite_eq_left h]
          exact ((sem _).2 h).2
        · have ax : d.value = .axiomDecl := by cases hv : d.value <;> simp_all [PointValue.body?]
          rw [show L = real from ite_eq_right h]
          exact inhabits ax vs len
    have info {cv' v hint} (he : c = .defnInfo cv' v hint) :
        cv' = cv ∧ v = tr b ∧ d.value.body?.isSome = true := by
      cases h : d.value <;> simp_all [c,pointInfo,PointValue.body?]
    have bodyLaw : Defn (MWith m.M c.name L) c := by
      intro cv' v hint he vs
      obtain ⟨rfl,rfl,h⟩ := info he
      rw [MWith_self]
      exact ⟨(congrFun (show L = valueLeaf m.M ps (tr b) from ite_eq_left h) vs).trans (eval_congr_M agree _ (rb h)),
        (WD_congr_M agree _ (rb h)).mp (((sem _).2 h).1)⟩
    have nr : ∀ a b d e f, c ≠ .recInfo a b d e f := by
      intros; cases h : d.value <;> simp [c,pointInfo,h]
    have nc : ∀ a b d e, c ≠ .ctorInfo a b d e := by
      intros; cases h : d.value <;> simp [c,pointInfo,h]
    have ni : ∀ a b, c ≠ .indInfo a b := by
      intros; cases h : d.value <;> simp [c,pointInfo,h]
    have wf : ConLeche.EnvWF (E.consC c) := by
      apply ConLeche.EnvWF.cons (ConLeche.litShapeOk_of_not_lit (cname ▸ name.literal)) m.wf _
        (.of_not_ind ni) (.of_not_ctor nc) (.of_not_rec nr)
      unfold ConLeche.ConstWF
      rw [val]
      obtain ⟨nv,lb,lv⟩ := bounds (n := n) (ps := ps) (arity.symm ▸ closed)
      refine ⟨nv,lv,ConLeche.Expr.constsResolve_mono res,lb,?_,fun a b d e f h => (nr a b d e f h).elim⟩
      intro cv' v hint he
      obtain ⟨rfl,rfl,h⟩ := info he
      obtain ⟨bv,bb,bl⟩ := bounds (n := n) (ps := ps) (arity.symm ▸ bc h)
      exact ⟨bv,bl,ConLeche.Expr.constsResolve_mono (rb h),bb⟩
    obtain ⟨m',hM,hB⟩ := harvestCons m L hc wf (cname ▸ name.basis) nr nc form bodyLaw
      (reduceOpsS_cons_fresh m.laws.reduce_ops hc agree (Or.inr (cname ▸ name.reduction)))
      (ownedLawsS_fresh m hc wf (cname ▸ name.primitive) (cname ▸ name.division) nr) (consTransport.lfp m hc wf agree)
    refine ⟨m',by rw [hM]; exact agree,by rw [hM]; exact offBase_MWith off L,cover.consValue hc hB ni nc,hB,?_⟩
    intro vs
    rw [hM,← cname,MWith_self]
    by_cases h : d.value.body?.isSome = true
    · simpa only [L,h,↓reduceIte,valueLeaf] using eval_congr_M agree (φ := ConLeche.Level.assign ps vs) _ (rb h)
    · simp [L,h]

end VLean.TermAdmission
