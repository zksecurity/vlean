import Proof.CoreSoundness.TermScope
import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.FamilyInduction
import Spec.CoreSoundness.Agreements.Quotient
import Proof.CoreSoundness.WitnessData.UncheckedQuotientLift
import Proof.CoreSoundness.QuotientWitness
import Proof.CoreSoundness.Frame
import Proof.CoreSoundness.Derivations
set_option autoImplicit false
namespace VLean.CoreSoundness.QuotientLift
open VLean.Core VLean.Core.Examples ConLeche.SetTheory ConLeche.SetModel ConLeche.Model ConLeche.Sem
open ConLeche (ρ₀)
open Examples.Lift

def target :=
  (((eqEnv₃ ConLeche.Env.empty).consC ConLeche.quotA).consC ConLeche.quotMkA).consC ConLeche.quotLiftA

private theorem modeled (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V target) := by
  obtain ⟨_,m,_,_⟩ := declBasisEq consTransport (EnvModel.empty (V := V))
    (env₃ := eqEnv₃ ConLeche.Env.empty) ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨q,_,_⟩ := declQuot consTransport (k := .type) m rfl rfl
  obtain ⟨mk,_,_⟩ := declQuot consTransport (k := .ctor) q rfl rfl
  obtain ⟨lift,_,_⟩ := declQuot consTransport (k := .lift) mk rfl rfl
  exact ⟨lift⟩

theorem agrees : EnvironmentAgreement source names target := by
  constructor
  · intro c p t k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ addr; cases addr
  · intro _ _ _ _ addr; cases addr
  · intro _ _ _ addr; cases addr
  · rintro _ _ _ _ ⟨addr,_⟩; cases addr
  · intro _ _ _ addr; cases addr
  · rintro _ _ _ _ (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩)
    · exact ⟨ConLeche.quotLiftA,rfl,rfl,by decide,rfl⟩
    · exact ⟨ConLeche.quotMkA,rfl,rfl,by decide,rfl⟩
  · intro _ _ _ _ _ _ value; contradiction

private theorem fires : QuotientRows.Reduction source (Red source) (DefEq source) .lift call reduct := by
  let w : QuotientRows.Row := {
    elim := 0, ctor := 1, recProvider := 2, ctorProvider := 2, first := [.zero], ctorLevels := [.zero],
    args := [carrier, relation, propSort, fn, proofArg, major], «prefix» := [carrier, relation, propSort, fn, proofArg],
    tail := [], ctorArgs := [carrier, relation, propSort], major := major, constructorApp := major, fn := fn, x := propSort }
  apply QuotientRows.ReductionWith.red_quot_lift w .zero (.succ .zero)
  · exact ⟨rfl,rfl,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩
  · rfl
  · exact Or.inl rfl
  · refine ⟨carrier,carrier,relation,relation,?_,?_,fun ne => (ne rfl).elim,?_,?_,fun ne => (ne rfl).elim⟩
    · exact .get_prev [carrier,relation,propSort,fn] _ _ _ (by decide)
        (.get_prev [carrier,relation,propSort] _ _ _ (by decide)
          (.get_prev [carrier,relation] _ _ _ (by decide)
            (.get_prev [carrier] _ _ _ (by decide) (.get_last [] _ _ rfl))))
    · exact .get_prev [carrier,relation] _ _ _ (by decide)
        (.get_prev [carrier] _ _ _ (by decide) (.get_last [] _ _ rfl))
    · exact .get_prev [carrier,relation,propSort,fn] _ _ _ (by decide)
        (.get_prev [carrier,relation,propSort] _ _ _ (by decide)
          (.get_prev [carrier,relation] _ _ _ (by decide) (.get_last [carrier] _ _ rfl)))
    · exact .get_prev [carrier,relation] _ _ _ (by decide) (.get_last [carrier] _ _ rfl)
  · refine ⟨?_,rfl,rfl,?_,Or.inl rfl,?_,rfl,?_,rfl⟩
    · exact .spine_app _ _ _ [carrier,relation,propSort,fn,proofArg]
        (.spine_app _ _ _ [carrier,relation,propSort,fn] (.spine_app _ _ _ [carrier,relation,propSort]
          (.spine_app _ _ _ [carrier,relation] (.spine_app _ _ _ [carrier]
            (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))))))
    · exact .get_prev [carrier,relation,propSort,fn] _ _ _ (by decide)
        (.get_last [carrier,relation,propSort] _ _ rfl)
    · exact .spine_app _ _ _ [carrier,relation] (.spine_app _ _ _ [carrier]
        (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))))
    · exact .get_last [carrier,relation] _ _ rfl
  · trivial
  · exact ⟨rfl,rfl⟩

private theorem liftRow (u : Level) (x : Expr) (hx : x.lbr = 0)
    (cert : Pos u ∨ Check source x carrier) :
    LiftReduction source ([carrier,relation,propSort,fn,proofArg,
      [carrier,relation,x].foldl Expr.app (.const 1 [u])].foldl Expr.app
        (.const 0 [u,.succ .zero])) (.app fn x) := by
  let major := [carrier, relation, x].foldl Expr.app (.const 1 [u])
  let w : QuotientRows.Row := {
    elim := 0, ctor := 1, recProvider := 2, ctorProvider := 2, first := [u], ctorLevels := [u],
    args := [carrier, relation, propSort, fn, proofArg, major], «prefix» := [carrier, relation, propSort, fn, proofArg],
    tail := [], ctorArgs := [carrier, relation, x], major := major, constructorApp := major, fn := fn, x := x }
  apply LiftReduction.red_quot_lift w u (.succ .zero)
  · exact ⟨rfl,rfl,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩
  · rfl
  · exact Or.inl rfl
  · refine ⟨carrier,carrier,relation,relation,?_,?_,fun ne => (ne rfl).elim,?_,?_,fun ne => (ne rfl).elim⟩
    · exact .get_prev [carrier,relation,propSort,fn] _ _ _ (by simp)
        (.get_prev [carrier,relation,propSort] _ _ _ (by simp)
          (.get_prev [carrier,relation] _ _ _ (by simp)
            (.get_prev [carrier] _ _ _ (by simp) (.get_last [] _ _ rfl))))
    · exact .get_prev [carrier,relation] _ _ _ (by simp)
        (.get_prev [carrier] _ _ _ (by simp) (.get_last [] _ _ rfl))
    · exact .get_prev [carrier,relation,propSort,fn] _ _ _ (by simp)
        (.get_prev [carrier,relation,propSort] _ _ _ (by simp)
          (.get_prev [carrier,relation] _ _ _ (by simp) (.get_last [carrier] _ _ rfl)))
    · exact .get_prev [carrier,relation] _ _ _ (by simp) (.get_last [carrier] _ _ rfl)
  · refine ⟨?_,rfl,rfl,?_,Or.inl rfl,?_,rfl,?_,rfl⟩
    · exact .spine_app _ _ _ [carrier,relation,propSort,fn,proofArg]
        (.spine_app _ _ _ [carrier,relation,propSort,fn] (.spine_app _ _ _ [carrier,relation,propSort]
          (.spine_app _ _ _ [carrier,relation] (.spine_app _ _ _ [carrier]
            (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h)))))))
    · exact .get_prev [carrier,relation,propSort,fn] _ _ _ (by simp)
        (.get_last [carrier,relation,propSort] _ _ rfl)
    · exact .spine_app _ _ _ [carrier,relation] (.spine_app _ _ _ [carrier]
        (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))))
    · exact .get_last [carrier,relation] _ _ rfl
  · rcases cert with hp | hx
    · exact .inl hp
    refine Or.inr ⟨carrier,carrier,?_,hx,fun ne => (ne rfl).elim⟩
    exact .get_prev [carrier,relation,propSort,fn] _ _ _ (by simp)
      (.get_prev [carrier,relation,propSort] _ _ _ (by simp)
        (.get_prev [carrier,relation] _ _ _ (by simp)
          (.get_prev [carrier] _ _ _ (by simp) (.get_last [] _ _ rfl))))
  · simp [closedPair,Expr.lbr,hx,carrier,relation,fn,proofArg,propSort]

theorem checkedRow : LiftReduction source checkedCall (.app fn proofArg) :=
  liftRow .zero proofArg rfl (.inr (.check_fvar _ _ ⟨rfl,rfl⟩))

theorem liftPins : QuotientLiftAgreement source names := by
  constructor <;> rintro c p ⟨_,_,decl⟩ <;> rcases decl with ⟨rfl,h,_⟩ | ⟨rfl,h,_⟩ <;> first | rfl | cases h

theorem checkedWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (_m : EnvModel V env), EnvironmentAgreement source names env ∧
      QuotientLiftAgreement source names ∧ LiftReduction source checkedCall (.app fn proofArg) ∧
      LiftReduction source positiveCall reduct := by
  obtain ⟨m⟩ := modeled V
  refine ⟨target,m,agrees,?_,?_,?_⟩
  · constructor <;> rintro c p ⟨_,_,decl⟩ <;> rcases decl with ⟨rfl,h,_⟩ | ⟨rfl,h,_⟩ <;> first | rfl | cases h
  · exact liftRow .zero proofArg rfl (.inr (.check_fvar _ _ ⟨rfl,rfl⟩))
  · exact liftRow (.succ .zero) propSort rfl (.inl (.lp_succ _))

private theorem valid : TermScoped (fun i => i < 2) call := by
  simp [call, major, carrier, relation, fn, proofArg, propSort, List.foldl, TermScoped, Expr.lbr, Expr.fvb]

private theorem fails {V : Type _} [ConLeche.SetTheory V] (m : EnvModel V target) :
    ¬Rules.RedSem m.M (fun _ => 0) 2 (term names id call) (term names id reduct) := by
  let φ : ConLeche.Name → Nat := fun _ => 0
  let σ : Nat → V := fun i => if i = 0 then unitSet else pt
  let A : V := unitSet
  let R : V := lamV A fun _ => lamV A fun _ => A
  let F : V := lamV A fun _ => A
  let B : V := univ 0
  have ha : A ∈ˢ (univ 0 : V) := unitSet_mem_univ 0
  have aty := IsTy_of_mem_univ ha
  have hb : B ∈ˢ (univ 1 : V) := univ_mem_univ 0
  have hr : R ∈ˢ relSpace V A :=
    lamV_mem (fun _ _ => lamV_mem (fun _ _ => ha) (fun _ _ => IsTy_univ 0)) (fun _ _ => IsTy_piV)
  have hf : F ∈ˢ piV A (fun _ => B) :=
    lamV_mem (fun _ _ => ha) (fun _ _ => IsTy_univ 0)
  have hp : (pt : V) ∈ˢ A := pt_mem_unitSet
  have hh : (pt : V) ∈ˢ quotInvSpace V A R F := by
    apply pt_mem_piV_of_ty V _ (fun _ _ => IsTy_piV)
    intro a ma
    apply pt_mem_piV_of_ty V _ (fun _ _ => IsTy_piV)
    intro b mb
    rw [mem_unitSet_iff.mp ma, mem_unitSet_iff.mp mb]
    exact pt_mem_piV_of_ty V (fun _ _ => pt_mem_eqv_self _) (fun _ _ => IsTy_eqv _ _)
  have hmk : m.M ConLeche.quotMkName [0] = (pt : V) := by
    have pin := m.laws.basis_pinned.val (ci := ConLeche.quotMkA) (vals := [0])
      (show target.find? ConLeche.quotMkName = _ from rfl) (by decide) (by decide)
      (show pinnedVal ConLeche.quotMkName [0] = some (quotMkV V 0) from rfl)
    exact pin.trans quotMkV_zero
  have hlift : m.M ConLeche.quotLiftName [0,1] = quotLiftV V 0 1 :=
    m.laws.basis_pinned.val (ci := ConLeche.quotLiftA) (show target.find? ConLeche.quotLiftName = _ from rfl)
      (by decide) (by decide) rfl
  have vmajor : eval m.M φ σ ρ₀ (term names id major) = pt := by
    change app (app (app (m.M ConLeche.quotMkName [0]) A) R) B = pt
    rw [hmk, app_pt, app_pt, app_pt]
  have vcall : eval m.M φ σ ρ₀ (term names id call) = A := by
    change appList (m.M ConLeche.quotLiftName [0,1])
      [A,R,B,F,pt,eval m.M φ σ ρ₀ (term names id major)] = A
    rw [hlift,vmajor]
    simpa [quotClass] using (quotLiftV_fired ha hr hb hf hh hp).trans (show app F pt = A from app_lamV hp)
  have vout : eval m.M φ σ ρ₀ (term names id reduct) = empty := by
    change app F B = empty
    dsimp only [F]
    rw [lamV_eq_graph (lamV_ne_pt_of (F := fun _ => A) hp aty.ne_pt)]
    exact app_graph_of_not_mem (fun h => (IsTy_univ 0).ne_pt (mem_unitSet_iff.mp h))
  have wrel : WellDenoted m.M φ σ ρ₀ (term names id relation) :=
    ⟨trivial,aty,fun _ _ => ⟨trivial,aty,fun _ _ => trivial⟩⟩
  have wfn : WellDenoted m.M φ σ ρ₀ (term names id fn) := ⟨trivial,aty,fun _ _ => trivial⟩
  have wmajor : WellDenoted m.M φ σ ρ₀ (term names id major) := by
    refine ⟨⟨⟨trivial,trivial,?_⟩,wrel,?_⟩,trivial,?_⟩
    · change AppliesTo (m.M ConLeche.quotMkName [0]) A
      rw [hmk]; exact appliesTo_pt _
    · change AppliesTo (app (m.M ConLeche.quotMkName [0]) A) R
      rw [hmk, app_pt]; exact appliesTo_pt _
    · change AppliesTo (app (app (m.M ConLeche.quotMkName [0]) A) R) B
      rw [hmk, app_pt, app_pt]; exact appliesTo_pt _
  have ok : SpineOk (quotLiftV V 0 1) [A,R,B,F,pt,pt] := by
    have f0 := quotLiftV_mem V 0 1
    have f1 := app_mem_piV f0 ha
    have f2 := app_mem_piV f1 hr
    have f3 := app_mem_piV f2 hb
    have f4 := app_mem_piV f3 hf
    have f5 := app_mem_piV f4 hh
    have majorMem : (pt : V) ∈ˢ quotSet 0 A R := by
      simpa [quotClass] using (quotClass_mem (R := R) (u := 0) hp)
    exact ⟨appliesTo_of_mem_piV f0 (IsTy_univ _) ha, appliesTo_of_mem_piV f1 (IsTy_relSpace V _) hr,
      appliesTo_of_mem_piV f2 (IsTy_univ _) hb, appliesTo_of_mem_piV f3 IsTy_piV hf,
      appliesTo_of_mem_piV f4 IsTy_piV hh,
      appliesTo_of_mem_piV f5 (IsTy_of_mem_univ (quotSet_mem_univ ha)) majorMem,trivial⟩
  have wcall : WellDenoted m.M φ σ ρ₀ (term names id call) := by
    let args := [carrier,relation,propSort,fn,proofArg,major].map (term names id)
    change WellDenoted _ _ _ _ (ConLeche.Expr.mkAppN (.const ConLeche.quotLiftName [.zero,.succ .zero]) args)
    apply WD_mkAppN_of_spineOk (f := .const ConLeche.quotLiftName [.zero,.succ .zero]) args trivial
    · intro x hx
      simp only [args,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | trivial | exact wrel | exact wfn | exact wmajor
    · change SpineOk (m.M ConLeche.quotLiftName [0,1]) [A,R,B,F,pt,eval m.M φ σ ρ₀ (term names id major)]
      rwa [hlift,vmajor]
  have placement : FvarsOk m.M φ σ (term names id call) := by
    intro l mem
    simp [call, major, relation, fn, proofArg, carrier, propSort, List.foldl, term,
      ConLeche.Expr.fvarLeaves] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨ha,trivial,IsTy_univ 0⟩
    · exact ⟨hp,trivial,aty⟩
    · exact ⟨ha,trivial,IsTy_univ 0⟩
  let r : Reindexing := ⟨fun i => i < 2,id,2,fun _ h => h,fun _ _ _ _ h => h⟩
  have frame := frameOfValidStore names r call valid rfl
  intro sem
  have wrong := ((sem frame).2.2 σ placement wcall (vcall ▸ aty.ne_pt)).2
  exact unitSet_ne_empty (vcall.symm.trans (wrong.trans vout))

private theorem representativeRejected {V : Type _} [ConLeche.SetTheory V] (m : EnvModel V target)
    (t : Expr) (mode : Bool) (checked : Check source propSort t) :
    ¬(t = carrier ∨ DefEq source t carrier mode) := by
  change Check source (.sort .zero) t at checked
  cases checked
  rintro (impossible | eq)
  · cases impossible
  · let w : World := ⟨fun i => i < 2,id,2,fun _ h => h,fun _ _ _ _ h => h⟩
    let r : Reindexing := ⟨w.available,w.index,w.depth,w.below,w.ordered⟩
    let φ : ConLeche.Name → Nat := fun _ => 0
    have sc : Scoped w.available carrier := ⟨by decide,by decide,trivial⟩
    have sem := eqSem (φ := φ) m agrees eq w trivial sc
    have fsort := frameOfValidStore names r typeSort trivial rfl
    have fcarrier := frameOfValidStore names r carrier ⟨by decide,rfl,by decide,trivial⟩ rfl
    let σ : Nat → V := fun _ => unitSet
    have place₁ : FvarsOk m.M φ σ (term names id typeSort) := by
      intro l h
      simp [typeSort,term,ConLeche.Expr.fvarLeaves] at h
    have place₂ : FvarsOk m.M φ σ (term names id carrier) := by
      intro l h
      simp [carrier,propSort,term,ConLeche.Expr.fvarLeaves] at h
      subst l
      exact ⟨unitSet_mem_univ 0,trivial,IsTy_univ 0⟩
    have bad : (univ 1 : V) = unitSet :=
      sem fsort fcarrier σ place₁ place₂ trivial trivial (IsTy_univ 1).ne_pt
        (IsTy_of_mem_univ (unitSet_mem_univ 0)).ne_pt
    exact pt_ne_empty (mem_unitSet_iff.mp (bad ▸ (empty_mem_univ (V := V) 1))).symm

theorem counterexample (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env) (m : EnvModel V env),
      EnvironmentAgreement source names env ∧ TermScoped (fun i => i < 2) call ∧
      (∀ t mode, Check source propSort t → ¬(t = carrier ∨ DefEq source t carrier mode)) ∧
      QuotientRows.Reduction source (Red source) (DefEq source) .lift call reduct ∧
      ¬Rules.RedSem m.M (fun _ => 0) 2 (term names id call) (term names id reduct) := by
  obtain ⟨m⟩ := modeled V
  exact ⟨target,m,agrees,valid,representativeRejected m,fires,fails m⟩

end VLean.CoreSoundness.QuotientLift
