import Proof.AdmissionSoundness.FamilyTable
import Proof.AdmissionSoundness.SealedCarrier

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Read the projection array directly from the member chosen by the seal.
-- The translation uses the actual former's level parameters, including for
-- a data projection on a structure with universe-polymorphic fields.
theorem assembledStructureTable {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (opens : OpenRows s j) (inst : ∀ a xs d t, j.inst a xs d t → Inst a xs d t)
    (linst : ∀ a us t, j.linst a us t → LInst a us t)
    {ms : List Publication} {f : FamilyContext} (member : Admission s j ms)
    (ctx : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ms) (hidx : f.indexCount.val = 0)
    (n : Names) (rows : (i : Fin (s.terms f.ctors).length) → CtorPosition s j f i.val)
    (singleton : (s.terms f.ctors).length = 1)
    (p : ConLeche.BlockShape) (np : p.nP = (s.terms f.params).length)
    (members : p.members = [assembledMember n rows]) :
    let row := rows ⟨0,by omega⟩
    let names := declarationNames n (formals s f.ind)
    let T := term names id (s.term (s.slot row.slot).ty)
    let nf := (s.exprArray row.fields).len.val
    ∃ t : ConLeche.ProjTable, ConLeche.blockTables p p.members = some [t] ∧
      (ConLeche.blockCapsAt p 0 false).eta = true ∧
      t.structName = n.constant f.ind.val ∧ t.ctor = n.constant row.slot.val ∧
      t.levelParams = formals s f.ind ∧ t.numParams = p.nP ∧ t.numFields = nf ∧
      ∀ i, i < nf → ∃ ds rest dom, T.stripPis (p.nP+i+1) = some (ds,rest) ∧
        ds[p.nP+i]? = some dom ∧ (t.entry i).body = dom.instantiateLift
        (ConLeche.structProjPs p.nP ++ (List.range i).map (ConLeche.structProjArgP (n.constant f.ind.val))).reverse := by
  let i : Fin (s.terms f.ctors).length := ⟨0,by omega⟩
  let row := rows i
  let dn := declarationNames n (formals s f.ind)
  let T := term dn id (s.term (s.slot row.slot).ty)
  have lps : p.lps = formals s f.ind := by simp [ConLeche.BlockShape.lps,members,assembledMember,familyFormer]
  have count := np.trans (familyParamCount v member ctx).symm
  have ctors : (assembledMember n rows).ctors =
      [(⟨dn.constant row.slot.val,p.lps,T⟩,(s.exprArray row.fields).len.val)] := by
    apply List.ext_getElem
    · simp [assembledMember,familyCtors,singleton]
    · intro k _ hsmall
      obtain rfl : k = 0 := by simpa using hsmall
      simp [assembledMember,familyCtors,familyFormer,lps,T,row,dn,i,declarationNames]
  obtain ⟨t,tables,eta,str,ctor,levels,params,fields,entries⟩ :=
    publishedStructureTable v opens inst linst row.row row.dataAt dn p _ members count hidx ctors false
  exact ⟨t,tables,eta,str,ctor,levels.trans lps,params.trans count.symm,fields,
    fun k hk => by simpa only [count,assembledMember,familyFormer,dn,row,i] using entries k hk⟩

end VLean.AdmissionSoundness
