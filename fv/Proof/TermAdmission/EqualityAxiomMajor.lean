import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.EqualityElimination
import Proof.TermAdmission.PublicAxiomMajors
import Proof.CoreSoundness.RuleObservations

/- A theorem after canonical Eq and an axiom of type `Eq Prop point point`.
Its proof applies Eq.rec to the axiom, which reduces by the K rule. Slots:
0 Eq, 1 Eq.refl, 2 Eq.rec, 3 the axiom, 4 the theorem. -/
set_option autoImplicit false
namespace VLean.TermAdmission.EqualityAxiomMajor
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (appCheck)
open Core.Families.Example.Equality (block member constructor recursorType constructorType formerType rhs)
open CoreSoundness.IotaWitness (spine)
open EqualityElimination (one prop point eqE statement proof motive elimPrefix before rhsInst
  typedFormer typedCtor typedRec checkPrefix checkStatement inferProof inferStatement substRhs)

def major := Expr.const 3 []
def axiomPoint : Point := ⟨3,.str .anonymous "eqProof",0,statement,.axiomDecl⟩
def body := Expr.app elimPrefix major
def kPoint : Point := ⟨4,.str .anonymous "eqK",0,statement,.theoremDecl body⟩

abbrev middle := publishPoint before axiomPoint
abbrev after := publishPoint middle kPoint

/-! Admission of the axiom and of the theorem. -/

private theorem freshThree : Fresh before 3 := by
  rintro n t q (old | ⟨e,he,eq,_,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> cases eq

private theorem freshFour : Fresh middle 4 := by
  rintro n t q ((old | ⟨e,he,eq,_,_⟩) | ⟨bad,_⟩)
  · exact old.elim
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> cases eq
  · cases bad

theorem axiomStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical [.family block]) p = true)
    before axiomPoint middle :=
  .admit freshThree (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ .zero ⟨_,checkStatement,.inl rfl⟩
    (fun _ bad => by cases bad) (fun _ bad => by cases bad)

private theorem axiomNames : NewNames [.family block] (.point axiomPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (3,.str .anonymous "eqProof") := List.mem_singleton.mp hc
  obtain rfl : prev = .family block := List.mem_singleton.mp hp
  change old ∈ [(0,ConLeche.eqName),(1,.str ConLeche.eqName "refl"),(2,.str ConLeche.eqName "rec")] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide

theorem reachesAxiom : Admits [.point axiomPoint,.family block] middle :=
  .point ReservedEquality.reaches axiomNames axiomStep.dispatch

theorem typedMajor : middle.1.constType 3 0 statement 0 := .inr ⟨rfl,rfl,rfl⟩

theorem checkMajor : Core.Check middle.1 middle.2 major statement :=
  baseFull (.check_const 3 0 0 [] _ _ rfl typedMajor (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

theorem checkBody : Core.Check middle.1 middle.2 body (.app (.app motive point) major) :=
  appCheck (Γ := middle) (A := statement) (B := .app (.app motive point) (.bvar 0))
    (checkPrefix (.inl typedFormer) (.inl typedCtor) (.inl typedRec) rfl rfl) checkMajor rfl (by decide) ⟨rfl,rfl⟩

theorem bodyConversion : Converts middle (.app (.app motive point) major) statement := by
  refine .inr (baseFull ?_)
  exact .defeq_red _ _ _ false false false (Recursive.betaChainRow (k := 1) rfl rfl) (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_const _ 0 [one] [prop,point,point] (spine 0 [one] [prop,point,point]) rfl
      (fun h => (h rfl).elim) (fun h => nomatch h))
    ⟨rfl,rfl,by simp⟩

theorem kStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical [.point axiomPoint,.family block]) p = true)
    middle kPoint after := by
  refine .admit freshFour (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ .zero ⟨_,checkStatementAt,.inl rfl⟩ ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkBody,bodyConversion⟩
where checkStatementAt := EqualityElimination.checkStatementAt (Γ := middle) (.inl typedFormer)

private theorem kNames : NewNames [.point axiomPoint,.family block] (.point kPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (4,.str .anonymous "eqK") := List.mem_singleton.mp hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl
  · obtain rfl : old = (3,.str .anonymous "eqProof") := List.mem_singleton.mp ho
    decide
  · change old ∈ [(0,ConLeche.eqName),(1,.str ConLeche.eqName "refl"),(2,.str ConLeche.eqName "rec")] at ho
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide

theorem reaches : Admits [.point kPoint,.point axiomPoint,.family block] after :=
  .point reachesAxiom kNames kStep.dispatch

/-! The K row at the root of the reduction, with the axiom as major premise. -/

def row : RecursorRows.Row :=
  ⟨2,1,0,0,[.zero,one],[one],[prop,point,motive,proof],[point],[],major,proof,[prop,point],[],rhs,rhsInst⟩

def reduct := Expr.app (.app (.app (.app rhsInst prop) point) motive) proof

private theorem afterCtor : after.1.constType 1 1 constructorType 0 := .inl (.inl typedCtor)
private theorem afterFormer : after.1.constType 0 1 formerType 0 := .inl (.inl typedFormer)

private theorem inferMajor : Core.Infer after.1 after.2 major statement :=
  baseFull (.infer_const 3 0 0 [] _ _ rfl (.inl typedMajor) (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

private theorem normalMajor : Recursive.Normal (Recursive.Full after.1 after.2) major 1 :=
  baseFull (.normal_shape _ 1 (.inl rfl) (.shape_const _ 3 [] [] (spine 3 [] []) rfl
    (fun h => (h rfl).elim) (fun h => nomatch h)))

private theorem normalProof : Recursive.Normal (Recursive.Full after.1 after.2) proof 1 :=
  baseFull (.normal_shape _ 1 (.inl rfl) (.shape_const _ 1 [one] [prop,point] (spine 1 [one] [prop,point]) rfl
    (fun h => (h rfl).elim) (fun h => nomatch h)))

/-- The axiom and Eq.refl are both proofs of the same proposition. -/
private theorem majorIrrelevant : Core.DefEq after.1 after.2 major proof true :=
  baseFull (.defeq_irrel major proof statement prop statement .zero true true (by decide) (by decide)
    inferMajor (inferStatement afterFormer) (.inl rfl) rfl (inferProof afterCtor) (fun h => (h rfl).elim)
    normalMajor normalProof ⟨rfl,rfl,by simp⟩)

theorem kRoot : Recursive.IotaStep after.1 after.2 (Recursive.Full after.1 after.2) .k body reduct := by
  apply Recursive.IotaStep.red_iota_k _ _ row
    (ty := statement) (family := statement) (c := 0) (is := [point])
  · exact ⟨rfl,rfl,spine 2 [.zero,one] [prop,point,motive,proof,point,major],.inr ⟨member,.head _,rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact spine 1 [one] [prop,point]
  · exact .inr ⟨member,.head _,rfl,rfl,rfl⟩
  · rfl
  · exact inferMajor
  · exact .inl rfl
  · exact fun _ => majorIrrelevant
  · rfl
  · exact .inr ⟨member,.head _,constructor,rfl,rfl,rfl⟩
  · exact spine 0 [one] [prop,point,point]
  · rfl
  · rfl
  · exact ⟨rfl,rfl,by decide,.inr ⟨member,.head _,constructor,rfl,rfl,rfl,rfl,rfl⟩,substRhs,rfl⟩
  · refine ⟨0,.inr ⟨member,.head _,constructor,.head _,rfl,rfl,rfl⟩,recursorType,
      .app (.app (.bvar 3) (.bvar 1)) (.bvar 0),.inl (.inl typedRec),?_,
      prop,inferStatement afterFormer,.zero,.inl rfl,rfl⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

theorem usesK : Recursive.UsesIota after.1 after.2 .k body reduct :=
  ⟨_,kRoot,fun _ h => h⟩

theorem reduceReduct : Core.Red after.1 after.2 reduct proof :=
  Recursive.betaChainRow (k := 3) rfl rfl

/-! Every interpretation of canonical Eq realizes the axiom by Eq.refl. -/

open ConLeche.Model ConLeche.SetTheory in
theorem sequential (V : Type _) [ConLeche.SetTheory V] :
    Sequential V [.family block,.point axiomPoint,.point kPoint] [] (fun _ _ => ConLeche.SetTheory.empty) := by
  change ∀ n E (m : EnvModel V E),
    Interprets V [.family block] n E m (fun _ _ => ConLeche.SetTheory.empty) → _
  intro n E m interp
  let e : Entry := ⟨constructor.toConstant,.ctor 0 0,1⟩
  have he : e ∈ block.entries := .tail _ (.head _)
  obtain ⟨ci,hit,_,len,ty,_⟩ := interp.2.2.1 block (.head _) e he
  obtain ⟨p,lev⟩ : ∃ p, ci.toConstantVal.levelParams = [p] := by
    match h : ci.toConstantVal.levelParams, len with
    | [p], _ => exact ⟨p,rfl⟩
  have typed := (m.const_ty _ ci hit [1] (by simp [lev])).2
  rw [ty,lev] at typed
  change _ ∈ˢ ConLeche.Sem.eval _ _ _ _ (term _ id constructorType) at typed
  simp [constructorType,Families.apps,term,level,declarationNames,ConLeche.Level.eval,ConLeche.Level.assign,
    Example.Equality.v,e,constructor,ConLeche.push] at typed
  have prop0 : (univ 0 : V) ∈ˢ univ 1 := univ_mem_univ 0
  have point0 : ConLeche.SetModel.piV (univ 0 : V) (fun x => x) ∈ˢ univ 0 := by
    rw [univ_zero]; exact ConLeche.SetModel.piV_mem_univZero_of (fun x hx => hx)
  refine ⟨fun _ => app (app (m.M (n.constant 1) [1]) (univ 0)) (ConLeche.SetModel.piV (univ 0 : V) (fun x => x)),?_,trivial⟩
  intro ps vs _ np nv
  obtain rfl : ps = [] := List.length_eq_zero_iff.mp np
  obtain rfl : vs = [] := List.length_eq_zero_iff.mp nv
  have h1 := ConLeche.SetModel.app_mem_piV typed prop0
  have goal := ConLeche.SetModel.app_mem_piV h1 point0
  simp [evaluate,axiomPoint,statement,eqE,prop,point,one,term,level,ConLeche.Level.eval,ConLeche.push] at goal ⊢
  exact goal

open ConLeche.SetTheory ConLeche.SetModel in
theorem publicAxiomChoice (V : Type _) [ConLeche.SetTheory V] :
    AxiomHypothesis V [.point kPoint,.point axiomPoint,.family Core.Families.Example.Equality.block] := by
  apply chooseAfterFamily V _ _ [.point kPoint]
  · intro q h; cases Declaration.point.inj (List.mem_singleton.mp h); exact fun impossible => PointValue.noConfusion impossible
  · rfl
  · intro m valid
    let cv := ConLeche.eqReflA.atLps (universeNames 1)
    have mem : cv ∈ ConLeche.constantsOf (translate [.family Core.Families.Example.Equality.block]) := by decide
    have typed := (valid _ mem [1] rfl).1
    change m ConLeche.eqReflName [1] ∈ˢ piV (univ 1) (fun α => piV α fun a =>
      app (app (app (m ConLeche.eqName [1]) α) a) a) at typed
    have prop0 : (univ 0 : V) ∈ˢ univ 1 := univ_mem_univ 0
    have pt0 : piV (univ 0 : V) (fun x => x) ∈ˢ univ 0 := by
      rw [univ_zero]
      exact piV_mem_univZero_of (fun _ hx => hx)
    let a := piV (univ 0 : V) (fun x => x)
    have first := app_mem_piV (A := univ 1)
      (B := fun α => piV α fun a => app (app (app (m ConLeche.eqName [1]) α) a) a) typed prop0
    have val := app_mem_piV (A := univ 0)
      (B := fun a => app (app (app (m ConLeche.eqName [1]) (univ 0)) a) a) first pt0
    exact ⟨app (app (m ConLeche.eqReflName [1]) (univ 0)) a,val⟩

/-- The statement of `reservedEqKWitness`. -/
theorem witness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let eqE (α a b : Expr) := Expr.app (.app (.app (.const 0 [one]) α) a) b
    let statement := eqE prop point point
    let proof : Expr := .app (.app (.const 1 [one]) prop) point
    let motive : Expr := .lam prop (.lam (eqE prop point (.bvar 0)) statement)
    let major : Expr := .const 3 []
    let axiomPoint : Point := ⟨3,.str .anonymous "eqProof",0,statement,.axiomDecl⟩
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point) major
    let d : Point := ⟨4,.str .anonymous "eqK",0,statement,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.point axiomPoint,.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      AxiomHypothesis V h.declarations ∧
      Γ.1.kind 3 = .axiomSlot ∧
      ∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .k body reduct ∧
      Core.Red Γ.1 Γ.2 reduct proof := by
  refine ⟨after,⟨_,reaches⟩,block,rfl,by decide,?_,publicAxiomChoice V,rfl,reduct,usesK,reduceReduct⟩
  intro x mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact fun pin => (of_decide_eq_false (by decide) pin).elim
  · exact .inr (.inl ⟨rfl,member,.head _,.inl rfl⟩)

end VLean.TermAdmission.EqualityAxiomMajor
