import Proof.Families.ProjectionBodies
import Proof.AdmissionSoundness.AssembledTable
import ConLeche.Verify.Inductives.DirectGen

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche
open ConLeche.Expr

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
