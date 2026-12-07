import Proof.TermAdmission.PublicIotaBridge
import Proof.TermAdmission.HistoryModel
import ConLeche.Verify.Inductives.TargetAuxFire

set_option autoImplicit false
namespace VLean.TermAdmission.PublicIotaBridge
open ConLeche ConLeche.Model ConLeche.SetTheory ConLeche.Sem
open ConLeche.SetTheory.Tower (FitsS)

private theorem listTelescopeResolves {E : Env} (ds : List ConLeche.Expr)
    (resolved : ∀ A ∈ ds, A.constsResolve E = true) :
    (ds.foldr ConLeche.Expr.forallE (ConLeche.Expr.sort .zero)).constsResolve E = true := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    exact Bool.and_eq_true_iff.mpr ⟨resolved d (.head _), ih (fun A h => resolved A (.tail _ h))⟩

private theorem resolvesStripPis {E : Env} {A : ConLeche.Expr} {n : Nat} {pre : List ConLeche.Expr} {last : ConLeche.Expr}
    (strip : A.stripPis n = some (pre,last)) (res : A.constsResolve E = true) :
    (∀ d ∈ pre, d.constsResolve E = true) ∧ last.constsResolve E = true := by
  induction n generalizing A pre last with
  | zero =>
    simp only [ConLeche.Expr.stripPis,Option.some.injEq,Prod.mk.injEq] at strip
    obtain ⟨rfl,rfl⟩ := strip
    exact ⟨by simp, res⟩
  | succ n ih =>
    cases A <;> try contradiction
    case forallE d b =>
      simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at strip
      obtain ⟨⟨tail,rest⟩,h,he⟩ := strip
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨reD,reB⟩ := Bool.and_eq_true_iff.mp res
      obtain ⟨rt,rr⟩ := ih h reB
      exact ⟨fun d' hd => (List.mem_cons.mp hd).elim (fun eq => eq.symm ▸ reD) (rt d'),rr⟩

private theorem resolvesInstantiateLift {E : Env} {xs : List ConLeche.Expr}
    (rx : ∀ a ∈ xs, a.constsResolve E = true) (A : ConLeche.Expr) (k : Nat)
    (rA : A.constsResolve E = true) : (A.instantiateLift xs k).constsResolve E = true := by
  induction A generalizing k with
  | bvar i =>
    unfold ConLeche.Expr.instantiateLift
    split
    · rfl
    · split
      · rw [constsResolve_liftLooseBVars]
        exact rx _ (List.getElem_mem ..)
      · rfl
  | _ => simp_all [ConLeche.Expr.instantiateLift,ConLeche.Expr.constsResolve]

theorem minorDomainsResolve {E : Env} {cv : ConstantVal} {mI rP i : Nat} {rl : RecRule} {p : IotaParts}
    (parts : iotaPartsOf cv mI rP i rl = some p) (res : cv.type.constsResolve E = true) :
    ∀ A ∈ p.fieldDoms, A.constsResolve E = true := by
  unfold iotaPartsOf at parts
  simp only [bind,Option.bind_eq_some_iff] at parts
  obtain ⟨⟨pre,doms,body,u⟩,frame,h⟩ := parts
  unfold iotaFrame at frame
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at frame
  obtain ⟨⟨pre',rest⟩,prefixRead,⟨doms',body'⟩,_,u',_,he⟩ := frame
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨hPre,hDoms,hBody,hU⟩
  subst pre' doms' body' u'
  cases head : body.getAppFn <;> simp only [head] at h <;> try contradiction
  case bvar k =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨q,_,⟨ds,inner⟩,hs,hh⟩ := h
    cases major : (doms.getD (mI-rP) default).getAppFn <;> simp only [major,pure,Option.some.injEq] at hh <;> try contradiction
    case const nm us =>
      subst p
      have preRefs := (resolvesStripPis prefixRead res).1
      have domRefs : (pre.getD q default).constsResolve E = true := by
        cases atQ : pre[q]? with
        | none =>
          rw [List.getD_eq_getElem?_getD,atQ]
          rfl
        | some A =>
          rw [List.getD_eq_getElem?_getD,atQ]
          exact preRefs A (List.mem_of_getElem? atQ)
      have fd := (resolvesStripPis hs domRefs).1
      intro A ha
      obtain ⟨j,hj,rfl⟩ := List.mem_mapIdx.mp ha
      rw [constsResolve_liftLooseBVars]
      exact fd ds[j] (List.getElem_mem hj)

theorem ctorDomainsResolve {E : Env} {cvj : ConstantVal} {cnP mI rP : Nat} {rl : RecRule} {p : IotaParts}
    (parts : iotaPartsAt cvj cnP mI rP rl = some p) (res : cvj.type.constsResolve E = true)
    (pins : ∀ a ∈ rl.iotaParams rP cnP, a.constsResolve E = true) :
    ∀ A ∈ p.fieldDoms, A.constsResolve E = true := by
  obtain ⟨_,body,_,hp,hf,_,_,_⟩ := iotaPartsAt_inv parts
  have renamed : (cvj.type.instantiateLevelParams cvj.levelParams
      (rl.ctorLevels cvj.levelParams)).constsResolve E = true := by
    rwa [ConLeche.Expr.constsResolve_instantiateLevelParams]
  have resolved := (resolvesStripPis hp renamed).2
  exact (resolvesStripPis hf
    (resolvesInstantiateLift (fun a h => pins a (List.mem_reverse.mp h)) _ _ resolved)).1

theorem FieldTransfer.agree {V : Type _} [SetTheory V] {E : Env} {M M' : Name → List Nat → V}
    {pre ds' ds : List ConLeche.Expr} (transfers : FieldTransfer M pre ds' ds) (agree : AgreeOn E M M')
    (preRefs : ∀ A ∈ pre, A.constsResolve E = true)
    (minorRefs : ∀ A ∈ ds', A.constsResolve E = true)
    (ctorRefs : ∀ A ∈ ds, A.constsResolve E = true) : FieldTransfer M' pre ds' ds := by
  intro B φ vs fits
  have refs₁ := listTelescopeResolves (E := E) (pre ++ ds')
    (fun A ah => (List.mem_append.mp ah).elim (preRefs A) (minorRefs A))
  have refs₂ := listTelescopeResolves (E := E) (pre ++ ds)
    (fun A ah => (List.mem_append.mp ah).elim (preRefs A) (ctorRefs A))
  rw [evalTele_foldr_body _ B (.sort .zero),← evalTele_congr_M agree _ ρ₀ refs₁] at fits
  rw [evalTele_foldr_body _ B (.sort .zero),← evalTele_congr_M agree _ ρ₀ refs₂]
  exact transfers _ _ _ fits

/-- Semantically reading a stored equation survives a model extension.
The recursor's well-formedness gives resolution even for a nested rule's explicit pins. -/
theorem IotaRead.extend {V : Type _} [SetTheory V] {E F : Env} {M M' : Name → List Nat → V}
    {cv : ConstantVal} {mI rP i : Nat} {rl : RecRule} {k : Bool} {rs : List RecRule} {name : Name}
    (read : IotaRead M E.find? cv mI rP i rl) (keep : Keeps E F) (agree : AgreeOn E M M')
    (wf : EnvWF E) (stored : E.find? name = some (.recInfo cv mI rP k rs)) (member : rl ∈ rs) :
    IotaRead M' F.find? cv mI rP i rl := by
  obtain ⟨p',p,cvj,np,nf,T,hp',found,hp,idx,levels,params,tr⟩ := read
  have ctorRefs := (wf.consts _ (Env.find?_mem found)).2.2.1
  have recWF := wf.consts _ (Env.find?_mem stored)
  have cvRefs := recWF.2.2.1
  have names : ∀ a ∈ rl.iotaParams rP np, a.constsResolve E = true := by
    cases hr : rl.fire with
    | nested us pins =>
      intro a ha
      simp only [RecRule.iotaParams,hr] at ha
      exact ((recWF.2.2.2.2.2 cv mI rP k rs rfl rl member).2.2.2.2 us pins hr).2.2.1 a ha |>.2.2.1
    | plain | levels =>
      intro a ha
      simp only [RecRule.iotaParams,hr] at ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      rfl
  refine ⟨p',p,cvj,np,nf,T,hp',keep _ _ found,hp,idx,levels,params,?_⟩
  intro pre rest known
  exact (tr pre rest known).agree agree (resolvesStripPis known cvRefs).1
    (minorDomainsResolve hp' cvRefs) (ctorDomainsResolve hp ctorRefs names)

end VLean.TermAdmission.PublicIotaBridge
