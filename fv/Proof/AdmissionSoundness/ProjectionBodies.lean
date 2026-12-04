import Proof.AdmissionSoundness.AssembledTable
import ConLeche.Verify.Inductives.DirectGen

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche
open ConLeche.Expr

private theorem levelsLift (ps : List Name) (us : List ConLeche.Level)
    (e : ConLeche.Expr) (d k : Nat) :
    (e.liftLooseBVars d k).instantiateLevelParams ps us =
      (e.instantiateLevelParams ps us).liftLooseBVars d k := by
  induction e generalizing k <;> simp_all [liftLooseBVars,instantiateLevelParams]
  split <;> rfl

private theorem levelsSubstitution (ps : List Name) (us : List ConLeche.Level)
    (args : List ConLeche.Expr) (e : ConLeche.Expr) (k : Nat) :
    (e.instantiateLift args k).instantiateLevelParams ps us =
      (e.instantiateLevelParams ps us).instantiateLift (args.map (·.instantiateLevelParams ps us)) k := by
  induction e generalizing k <;> simp_all [instantiateLift,instantiateLevelParams]
  split
  · rfl
  · split <;> simp_all [levelsLift,instantiateLevelParams]

private theorem stripInstance (ps : List Name) (us : List ConLeche.Level)
    {e rest : ConLeche.Expr} {ds : List ConLeche.Expr} {n : Nat}
    (h : e.stripPis n = some (ds,rest)) :
    (e.instantiateLevelParams ps us).stripPis n =
      some (ds.map (·.instantiateLevelParams ps us),rest.instantiateLevelParams ps us) := by
  induction n generalizing e ds with
  | zero => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a b =>
      obtain ⟨⟨tail,r⟩,ht,h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [instantiateLevelParams,stripPis,ih ht]

private theorem residualOpen {e r : ConLeche.Expr} {args : List ConLeche.Expr}
    (h : ConLeche.piResidual e args = some r) : ∃ ds, instPisAt args e = some (ds,r) := by
  induction args generalizing e with
  | nil => exact ⟨[],congrArg (fun x => some ([],x)) (Option.some.inj h)⟩
  | cons a xs ih =>
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨ds,hd⟩ := ih h
      exact ⟨A :: ds,by simp [instPisAt,hd]⟩

-- Applying a closed declaration telescope exposes its next domain with the
-- actual universe and term arguments substituted in their binder positions.
theorem residualDomain {e a b : ConLeche.Expr} {ds : List ConLeche.Expr}
    (ks : List Name) (us : List ConLeche.Level) (args : List ConLeche.Expr)
    (strip : e.stripPis args.length = some (ds,.forallE a b)) {A B : ConLeche.Expr}
    (res : ConLeche.piResidual (e.instantiateLevelParams ks us) args = some (.forallE A B)) :
    A = instSeq args (args.length - 1) (a.instantiateLevelParams ks us) := by
  obtain ⟨_,peel⟩ := residualOpen res
  have more := stripPis_append _ strip (m := 1) (show (ConLeche.Expr.forallE a b).stripPis 1 = some ([a],b) from rfl)
  have length := stripPis_length _ strip
  have atD : (ds ++ [a])[args.length]? = some a := by simp [← length]
  obtain ⟨_,head⟩ := instPisAt_head args (mrem := 0) (b := a.instantiateLevelParams ks us) peel (stripInstance ks us more)
    (by rw [List.getElem?_map,atD]; rfl)
  exact (ConLeche.Expr.forallE.inj head).1

private theorem projectionSubstitutes (T : Name) (i : Nat) (ps : List ConLeche.Expr) (x : ConLeche.Expr)
    (closed : ∀ a ∈ ps, a.looseBVarsBounded 0 = true) (cx : x.looseBVarsBounded 0 = true) :
    (structProjPs ps.length ++ (List.range i).map (structProjArgP T)).map
      (instSeq (ps ++ [x]) ps.length) = ps ++ etaProjs T x i := by
  have cl : ∀ a ∈ ps ++ [x], a.looseBVarsBounded 0 = true := by
    intro a ha; rcases List.mem_append.mp ha with h|h
    · exact closed _ h
    · exact List.mem_singleton.mp h ▸ cx
  have atVar (k : Nat) (hle : k ≤ ps.length) := instSeq_bvar (ps ++ [x]) ps.length k cl hle
    (by simp; omega)
  rw [List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp [structProjPs]
    · intro k h1 h2
      have h := atVar (ps.length-k) (Nat.sub_le ..)
      rw [show ps.length-(ps.length-k) = k by omega,List.getElem?_append_left h2,List.getElem?_eq_getElem h2] at h
      simpa [structProjPs] using (Option.some.inj h).symm
  · have h := atVar 0 (Nat.zero_le _)
    have h0 : instSeq (ps ++ [x]) ps.length (.bvar 0) = x := by simpa using h.symm
    simp [etaProjs,structProjArgP,List.map_map,Function.comp_def,instSeq_proj,h0]

-- The table entry and the constructor residual can be compared at arbitrary
-- actual parameters, a subject and universe instance, including proof fields.
theorem generatedProjectionBody {tbl : ProjTable} {T : ConLeche.Expr} {idx : Nat}
    (bounded : T.looseBVarsBounded 0 = true) {ds : List ConLeche.Expr} {dom rest : ConLeche.Expr}
    (strip : T.stripPis (tbl.numParams+idx+1) = some (ds,rest))
    (atDom : ds[tbl.numParams+idx]? = some dom)
    (body : (tbl.entry idx).body = dom.instantiateLift
      (structProjPs tbl.numParams ++ (List.range idx).map (structProjArgP tbl.structName)).reverse)
    (us : List ConLeche.Level) (ps : List ConLeche.Expr) (x : ConLeche.Expr)
    (hp : ps.length = tbl.numParams) (cx : x.looseBVarsBounded 0 = true)
    (cp : ∀ a ∈ ps, a.looseBVarsBounded 0 = true) {a b : ConLeche.Expr}
    (res : ConLeche.piResidual (T.instantiateLevelParams tbl.levelParams us) (ps ++ etaProjs tbl.structName x idx) =
      some (.forallE a b)) : (tbl.entry idx).typeAt us ps x = a := by
  let subs := structProjPs tbl.numParams ++ (List.range idx).map (structProjArgP tbl.structName)
  let args := ps ++ etaProjs tbl.structName x idx
  have ls : subs.length = tbl.numParams+idx := by simp [subs,structProjPs]
  have la : args.length = tbl.numParams+idx := by simp [args,etaProjs,hp]
  obtain ⟨_,peel⟩ := residualOpen res
  have inst := stripInstance tbl.levelParams us strip
  obtain ⟨_,head⟩ := instPisAt_head args (b := dom.instantiateLevelParams tbl.levelParams us) (mrem := 0) peel (by simpa only [la] using inst)
    (by simp [la,List.getElem?_map,atDom])
  have cl : ∀ v ∈ ps ++ [x], v.looseBVarsBounded 0 = true := by
    intro v hv; rcases List.mem_append.mp hv with h|h
    · exact cp _ h
    · exact List.mem_singleton.mp h ▸ cx
  have hdom := stripPis_binder_bounded _ strip bounded _ dom atDom
  let D := dom.instantiateLevelParams tbl.levelParams us
  have hD : D.looseBVarsBounded (tbl.numParams + idx) = true := by
    simpa [D,looseBVarsBounded_instantiateLevelParams] using hdom
  have collapse := instSeq_instSeqLift (ps ++ [x]) tbl.numParams cl (by simp [hp]) subs
    (structProjArgs_bounded _ _ _) D
  have image : subs.map (instSeq (ps ++ [x]) tbl.numParams) = args := by
    simpa only [hp] using projectionSubstitutes tbl.structName idx ps x cp cx
  rw [image,ls,instSeq_eq_self_of_bounded _ _ hD (by simp [hp]; omega)] at collapse
  have levels : subs.map (·.instantiateLevelParams tbl.levelParams us) = subs := by
    simp [subs,structProjPs,structProjArgP,List.map_map,Function.comp_def,instantiateLevelParams]
  rw [ProjEntry.typeAt_eq_instSpine _ _ hp,instSpine_eq_instSeq,body]
  change instSeq (ps ++ [x]) tbl.numParams
    ((dom.instantiateLift subs.reverse).instantiateLevelParams tbl.levelParams us) = a
  rw [levelsSubstitution,List.map_reverse,levels,← instSeqLift_eq_instantiateLift]
  rw [ls,collapse,← la]
  exact (ConLeche.Expr.forallE.inj head).1.symm

-- Instantiate the residual identity on the structurally generated table
-- from the sealed constructor. This is the body equality in ProjectionBodiesAgree.
theorem assembledProjectionBodies {s : AdmissionRules.Store} {j : AdmissionRules.Inputs s}
    {reserved buses} (v : s.Valid j reserved buses) (opens : OpenRows s j)
    (inst : ∀ a xs d t, j.inst a xs d t → Core.Inst a xs d t)
    (linst : ∀ a us t, j.linst a us t → Core.LInst a us t)
    {ms : List AdmissionRules.Publication} {f : AdmissionRules.FamilyContext}
    (member : AdmissionRules.Admission s j ms)
    (ctx : (⟨1,.free,.familyContext f⟩ : AdmissionRules.Publication) ∈ ms) (hidx : f.indexCount.val = 0)
    (n : CoreSoundness.Names) (rows : (i : Fin (s.terms f.ctors).length) → CtorPosition s j f i.val)
    (singleton : (s.terms f.ctors).length = 1)
    (p : BlockShape) (np : p.nP = (s.terms f.params).length)
    (members : p.members = [assembledMember n rows]) :
    let row := rows ⟨0,by omega⟩
    let T := CoreSoundness.term (CoreSoundness.declarationNames n (formals s f.ind)) id (s.term (s.slot row.slot).ty)
    let nf := (s.exprArray row.fields).len.val
    ∃ tbl, blockTables p p.members = some [tbl] ∧ (blockCapsAt p 0 false).eta = true ∧
      tbl.structName = n.constant f.ind.val ∧ tbl.ctor = n.constant row.slot.val ∧
      tbl.levelParams = formals s f.ind ∧ tbl.numParams = p.nP ∧ tbl.numFields = nf ∧
      ∀ i, i < nf → ∀ (us : List ConLeche.Level) (ps : List ConLeche.Expr) (x : ConLeche.Expr), ps.length = p.nP → x.looseBVarsBounded 0 = true →
        (∀ a ∈ ps, a.looseBVarsBounded 0 = true) → ∀ a b,
        ConLeche.piResidual (T.instantiateLevelParams (formals s f.ind) us)
          (ps ++ etaProjs (n.constant f.ind.val) x i) = some (.forallE a b) →
        (tbl.entry i).typeAt us ps x = a := by
  let row := rows ⟨0,by omega⟩
  obtain ⟨tbl,ht,eta,st,ctor,lp,params,fields,entries⟩ :=
    assembledStructureTable v opens inst linst member ctx hidx n rows singleton p np members
  refine ⟨tbl,ht,eta,st,ctor,lp,params,fields,?_⟩
  intro i hi us ps x len closed psClosed a b residual
  obtain ⟨ds,rest,dom,strip,get,body⟩ := entries i hi
  let T := CoreSoundness.term (CoreSoundness.declarationNames n (formals s f.ind)) id (s.term (s.slot row.slot).ty)
  apply generatedProjectionBody (T := T) _ (params ▸ strip) (params ▸ get)
    (by simpa only [st,params] using body) us ps x (len.trans params.symm) closed psClosed
    (by simpa only [lp,st] using residual)
  have bound := (templateBounds v row.stored (.inl rfl)).2.1
  apply ConLeche.Expr.looseBVarsBounded_iff.mpr
  simp [T,CoreSoundness.boundedTerm,bound]

end VLean.AdmissionSoundness
