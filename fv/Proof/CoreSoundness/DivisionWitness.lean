import Proof.CoreSoundness.AgreementConstruction
import Proof.CoreSoundness.PrimitiveWitness

set_option autoImplicit false
namespace VLean.CoreSoundness.DivisionWitness
open VLean.Core ConLeche.Model ConLeche.SetModel ConLeche.SetTheory ConLeche.Sem
open ConLeche (Env ConstantVal ConstantInfo Name SetTheory EnvWF)
open PrimitiveWitness (operation applied operationType)

variable {V : Type _} [SetTheory V]

private def leCode (x y : Nat) := if x ≤ y then 1 else 0
private noncomputable def predecessor : V := lamV omega (Tower.natFibre fun k => vnat (k-1))

private theorem predecessor_at (k : Nat) :
    app (predecessor : V) (vnat k) = vnat (k-1) := by
  simp only [predecessor,app_lamV (vnat_mem_omega _),Tower.natFibre_vnat]

private theorem predecessor_type : (predecessor : V) ∈ˢ piV omega (fun _ => omega) := by
  apply lamV_mem _ (fun _ _ => IsTy_omega)
  intro x hx
  obtain ⟨k,rfl⟩ := mem_omega_iff.mp hx
  rw [Tower.natFibre_vnat]
  exact vnat_mem_omega _

private noncomputable def extendValues (M : Name → List Nat → V) (n : Name) (ks : List Nat) : V :=
  if n = ConLeche.natPredName then predecessor
  else if n = ConLeche.natSubName then operation Nat.sub
  else if n = ConLeche.natBleName then operation leCode
  else if n = ConLeche.natDivName then operation Nat.div
  else M n ks

private structure Values (M : Name → List Nat → V) : Prop where
  nat : M ConLeche.natName [] = omega
  zero : M ConLeche.natZeroName [] = vnat 0
  succ : M ConLeche.natSuccName [] = natSuccV V
  bool : M ConLeche.boolName [] = omega
  falsity : M ConLeche.boolFalseName [] = vnat 0
  truth : M ConLeche.boolTrueName [] = vnat 1
  pred : M ConLeche.natPredName [] = predecessor
  sub : M ConLeche.natSubName [] = operation Nat.sub
  ble : M ConLeche.natBleName [] = operation leCode
  div : M ConLeche.natDivName [] = operation Nat.div

private theorem extendedModel (V : Type _) [SetTheory V] :
    ∃ m : EnvModel V PrimitiveWitness.target, Values m.M := by
  obtain ⟨base,m,hm⟩ := PrimitiveWitness.modelWithPackage V
  have agr : AgreeOn PrimitiveWitness.target m.M (extendValues m.M) := by
    intro n found
    funext ks
    unfold extendValues
    repeat' first | split <;> rename_i eq | (subst n; contradiction)
    rfl
  let next := m.agree agr (m.laws.agree m.wf agr)
    fun D hD => LfpOk.transport m.wf agr (fun _ _ hf _ => hf) (m.lfp_ok D hD)
  refine ⟨next,?_⟩
  change Values (extendValues m.M)
  rw [hm]
  exact ⟨PrimitiveWitness.natValue base,PrimitiveWitness.zeroValue base,PrimitiveWitness.succValue base,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def natTy := ConLeche.Expr.const ConLeche.natName []
private def binaryTy (cod : Name) := ConLeche.Expr.forallE natTy (.forallE natTy (.const cod []))
private def predDecl : ConstantVal := ⟨ConLeche.natPredName,[],.forallE natTy natTy⟩
private def subDecl : ConstantVal := ⟨ConLeche.natSubName,[],binaryTy ConLeche.natName⟩
private def bleDecl : ConstantVal := ⟨ConLeche.natBleName,[],binaryTy ConLeche.boolName⟩
private def divDecl : ConstantVal := ⟨ConLeche.natDivName,[],binaryTy ConLeche.natName⟩

private theorem typed {M : Name → List Nat → V} (h : Values M) {c : ConstantVal}
    (which : c ∈ [predDecl,subDecl,bleDecl,divDecl]) : ConstTy M (.axiomInfo c) := by
  intro vs len
  have empty : vs.length = 0 := by
    simp at which
    rcases which with rfl|rfl|rfl|rfl <;> exact len
  obtain rfl := List.length_eq_zero_iff.mp empty
  simp at which
  rcases which with rfl|rfl|rfl|rfl
  all_goals
    change WellDenotedTy M _ _ _ _ ∧ M _ [] ∈ˢ eval M _ _ _ _
    simp only [predDecl,subDecl,bleDecl,divDecl,binaryTy,natTy,ConstantInfo.name,ConstantInfo.toConstantVal,
      WellDenotedTy,WD_forallE,WD_const,eval_const,eval_forallE,List.map_nil,h.nat,h.bool,
      h.pred,h.sub,h.ble,h.div]
    first
      | exact ⟨⟨⟨trivial,IsTy_omega,fun _ _ => trivial,fun _ _ => IsTy_omega⟩,IsTy_piV⟩,predecessor_type⟩
      | exact ⟨⟨⟨trivial,IsTy_omega,fun _ _ => ⟨trivial,IsTy_omega,fun _ _ => trivial,fun _ _ => IsTy_omega⟩,
          fun _ _ => IsTy_piV⟩,IsTy_piV⟩,operationType _⟩

private theorem succ_at (k : Nat) : app (natSuccV V) (vnat k) = vnat (k+1) := by
  rw [natSuccV_app V (vnat_mem_omega k),vnat,natsucc]

private theorem structuralEquations {M : Name → List Nat → V} (v : Values M) {c : Name}
    (which : c ∈ [ConLeche.natPredName,ConLeche.natSubName,ConLeche.natBleName]) :
    PrimitiveWitness.Equations M c := by
  intro eq member φ x y hx hy
  rw [v.nat] at hx hy
  obtain ⟨k,rfl⟩ := mem_omega_iff.mp hx
  obtain ⟨l,rfl⟩ := mem_omega_iff.mp hy
  simp at which
  rcases which with rfl|rfl|rfl
  all_goals
    simp +decide [ConLeche.natOpEquations] at member
    rcases member with (rfl|rfl|rfl) <;>
      simp only [eval_app,eval_const,eval_fvar,List.map_nil,natVars_zero,natVars_one,v.zero,v.succ,
        v.pred,v.sub,v.ble,v.truth,v.falsity,succ_at,predecessor_at,applied] <;>
      simp [leCode,Nat.sub_sub]

private theorem divisionClauses {M : Name → List Nat → V} (v : Values M) (x y : V)
    (hx : x ∈ˢ M ConLeche.natName []) (hy : y ∈ˢ M ConLeche.natName []) :
    ConLeche.Semantics.DivModClausesV V (fun n => M n []) ConLeche.natDivName x y := by
  rw [v.nat] at hx hy
  obtain ⟨k,rfl⟩ := mem_omega_iff.mp hx
  obtain ⟨l,rfl⟩ := mem_omega_iff.mp hy
  simp +decide only [ConLeche.Semantics.DivModClausesV,↓reduceIte,v.zero,v.succ,v.truth,
    v.falsity,v.div,v.ble,v.sub,applied,succ_at]
  have le_of_true (a b : Nat) (eq : (vnat (leCode a b) : V) = vnat 1) : a ≤ b := by
    have e := vnat_inj eq
    unfold leCode at e
    split at e <;> omega
  have lt_of_false (a b : Nat) (eq : (vnat (leCode a b) : V) = vnat 0) : b < a := by
    have e := vnat_inj eq
    unfold leCode at e
    split at e <;> omega
  constructor
  · intro order positive
    apply congrArg vnat
    change k / l = (k - l) / l + 1
    rw [Nat.div_eq_ite k l, ite_eq_left ⟨le_of_true _ _ positive,le_of_true _ _ order⟩]
  constructor
  · intro order
    change vnat (k / l) = vnat 0
    rw [Nat.div_eq_of_lt (lt_of_false _ _ order)]
  · intro zero
    have eq := lt_of_false _ _ zero
    have : l = 0 := by omega
    change vnat (k / l) = vnat 0
    simp [this]

private def withPred := PrimitiveWitness.target.consC (.axiomInfo predDecl)
private def withSub := withPred.consC (.axiomInfo subDecl)
private def withBle := withSub.consC (.axiomInfo bleDecl)
private def divInfo := ConstantInfo.axiomInfo divDecl
private def target := withBle.consC divInfo

private theorem modeled (V : Type _) [SetTheory V] : ∃ m : EnvModel V target, Values m.M := by
  obtain ⟨start,values⟩ := extendedModel V
  obtain ⟨p,hp⟩ := PrimitiveWitness.extend start predDecl (by decide) (by decide) (by decide) (by decide)
    (fun _ => ⟨by decide,by decide,structuralEquations values (by decide)⟩) (typed values (by decide))
  have vp : Values p.M := hp ▸ values
  obtain ⟨s,hs⟩ := PrimitiveWitness.extend p subDecl (by decide) (by decide) (by decide) (by decide)
    (fun _ => ⟨by decide,by decide,structuralEquations vp (by decide)⟩) (typed vp (by decide))
  have vs : Values s.M := hs ▸ vp
  obtain ⟨m,hm⟩ := PrimitiveWitness.extend s bleDecl (by decide) (by decide) (by decide) (by decide)
    (fun _ => ⟨by decide,by decide,structuralEquations vs (by decide)⟩) (typed vs (by decide))
  have vm : Values m.M := hm ▸ vs
  have fresh : withBle.find? divInfo.name = none := by decide
  have wf : EnvWF target :=
    ConLeche.EnvWF.cons (by decide) m.wf ⟨by decide,by decide,by decide,by decide,
      (fun _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
      (.of_not_ind (fun _ _ h => nomatch h)) (.of_not_ctor (fun _ _ _ _ h => nomatch h))
      (.of_not_rec (fun _ _ _ _ _ h => nomatch h))
  have same : MWith m.M divInfo.name (m.M divInfo.name) = m.M := by
    funext n; simp [MWith]; rintro rfl; rfl
  have agr := agreeOn_MWith (M := m.M) (m.M divInfo.name) fresh
  have dm : DivMod target (MWith m.M divInfo.name (m.M divInfo.name)) := by
    intro n member ci found
    by_cases eq : divInfo.name = n
    · subst n; rw [same]
      exact ⟨by decide,by decide,divisionClauses vm⟩
    · exact divModS_entry_cons m.laws.div_mod fresh agr member eq found
  obtain ⟨result,hresult,_⟩ := harvestCons m (c₀ := divInfo) (m.M divInfo.name) fresh wf (by decide)
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (by rw [same]; exact typed vm (by decide : divDecl ∈ [predDecl,subDecl,bleDecl,divDecl]))
    (fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops fresh agr (.inr (by decide)))
    ⟨natOpsS_cons_fresh m.laws.nat_ops fresh agr (by decide),dm,
      recRulesS_cons_fresh consTransport m fresh wf agr (fun _ _ _ _ _ h => nomatch h),
      consTransport.tower_ok m fresh wf agr⟩ (consTransport.lfp m fresh wf agr)
  exact ⟨result,(hresult.trans same) ▸ vm⟩

private def sourceNat := Expr.const 0 []
private def sourceType := Expr.pi sourceNat (.pi sourceNat sourceNat)
private def source : Environment := { Examples.natEnv with
  natOpClass := fun c => if c = 1 then 4 else 0
  constType := fun c n t p => n = 0 ∧ p = 1 ∧
    ((c = 0 ∧ t = Examples.typeSort) ∨ (c = 1 ∧ t = sourceType)) }

private def names : Names :=
  ⟨fun i => if i = 0 then ConLeche.natName else ConLeche.natDivName,fun i => .num .anonymous i⟩

private theorem agreement : EnvironmentAgreement source names target := by
  constructor
  · rintro c p t k cls pos hi ⟨_,_,h⟩
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> subst k
    · exact (Nat.not_lt_zero _ pos).elim
    · rfl
  · intro _ _ _ _ h; contradiction
  · intro _ _ _ _ h; contradiction
  · intro _ _ _ h; contradiction
  · rintro _ _ _ _ ⟨h,_⟩; contradiction
  · intro c _ _ h _
    change (c == 0) = true at h
    obtain rfl := beq_iff_eq.mp h
    exact ⟨rfl,rfl⟩
  · rintro c n p t ⟨rfl,rfl,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨_,rfl,rfl,.nil,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

open Primitive Arithmetic

private theorem sevenDivTwo :
    Red source (app₂ 1 (.natLit 7) (.natLit 2)) (.natLit 3) := by
  let absent : ReadFlags := ⟨false,false⟩
  have skip (e : Expr) : absent.skips e e e := by intro b _; cases b <;> rfl
  have steps (e : Expr) : absent.steps (Red source) e e e := by intro b h; cases b <;> cases h
  exact .red_nat_div 1 1 sourceType _ _ _ _ ⟨[7],by decide⟩ ⟨[2],by decide⟩
    ⟨[3],by decide⟩ ⟨[3],by decide⟩ ⟨[1],by decide⟩ ⟨[6],by decide⟩ ⟨[1],by decide⟩
    (by unfold natBounded; decide) rfl ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩ absent absent
    (steps _) (skip _) (steps _) (skip _) (by decide)
    (.nat_product_small (by decide) (by decide) (by decide) ⟨2,0,3,0,0,0,0,by decide⟩)
    (.nat_add_snoc 0 false false .nat_add_nil rfl) (.nat_add_snoc 0 false false .nat_add_nil rfl)
    rfl ⟨rfl,rfl⟩

theorem installed (V : Type _) [ConLeche.SetTheory V] :
    ∃ (source : Environment) (names : Names) (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env)
      (slot provider : Nat) (ty : Expr),
      Recursive.Agreements source RecursorRows.emptyDeclarations names env ∧ source.natOpClass slot = 4 ∧
      source.constType slot 0 ty provider ∧ names.constant slot = ConLeche.natDivName ∧
      (env.find? ConLeche.natDivName).isSome = true ∧
      Red source (Primitive.app₂ slot (.natLit 7) (.natLit 2)) (.natLit 3) ∧
      ConLeche.SetTheory.app (ConLeche.SetTheory.app (m.M (names.constant slot) [])
        (ConLeche.SetTheory.vnat 7)) (ConLeche.SetTheory.vnat 2) = ConLeche.SetTheory.vnat 3 := by
  obtain ⟨m,v⟩ := modeled V
  refine ⟨source,names,target,m,1,1,sourceType,emptyAgreement agreement (fun _ _ _ _ h => h.elim) (fun _ => rfl),rfl,⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩,
    rfl,rfl,sevenDivTwo,?_⟩
  change app (app (m.M ConLeche.natDivName []) (vnat 7)) (vnat 2) = vnat 3
  rw [v.div,applied]

end VLean.CoreSoundness.DivisionWitness
