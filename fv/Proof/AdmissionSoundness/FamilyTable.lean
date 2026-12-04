import Proof.AdmissionSoundness.StructureTable

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche (BlockShape MemberShape ProjTable)

-- The same table is generated at proof and data grades. Its entries use
-- the parameter list and all preceding projections from the *published*
-- constructor's telescope, including dependencies of later data fields.
theorem publishedStructureTable {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : OpenRows s j) (inst : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    (linst : ∀ e us out, j.linst e us out → LInst e us out)
    {pubs : List Publication} (row : InductiveFamily s j pubs) {k np nf rank : Cell}
    (hit : (⟨1,.free,.ctorData k np nf rank⟩ : Publication) ∈ pubs)
    (n : Names) (p : BlockShape) (ms : MemberShape) (one : p.members = [ms])
    (params : p.nP = np.val) (indices : ms.nIdx = 0)
    (ctors : ms.ctors = [(⟨n.constant k.val,p.lps,term n id (s.term (s.slot k).ty)⟩,nf.val)])
    (recursive : Bool) :
    ∃ t : ProjTable, ConLeche.blockTables p p.members = some [t] ∧
      (ConLeche.blockCapsAt p 0 recursive).eta = !recursive ∧
      t.structName = ms.declared.name ∧ t.ctor = n.constant k.val ∧
      t.levelParams = p.lps ∧ t.numParams = np.val ∧ t.numFields = nf.val ∧
      ∀ i, i < nf.val → ∃ ds rest dom,
      (term n id (s.term (s.slot k).ty)).stripPis (np.val+i+1) = some (ds,rest) ∧
      ds[np.val+i]? = some dom ∧ (t.entry i).body = dom.instantiateLift
        (ConLeche.structProjPs np.val ++ (List.range i).map (ConLeche.structProjArgP ms.declared.name)).reverse := by
  obtain ⟨bs,bodies,_,entries⟩ := familyCtorBodies v providers inst linst row hit n ms.declared.name
  let t : ProjTable := ⟨ms.declared.name,p.lps,np.val,n.constant k.val,nf.val,bs⟩
  refine ⟨t,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · simp [one,ConLeche.blockTables,ConLeche.MemberShape.structCtor?,ctors,indices,params,bodies,t]
  · simp [ConLeche.blockCapsAt,one,List.getD,ctors,indices]
  · intro i hi
    obtain ⟨ds,rest,dom,peel,get,body⟩ := entries i hi
    exact ⟨ds,rest,dom,peel,get,body⟩

-- There is no structure table for a member with two or more constructors.
theorem enumerationTables (p : BlockShape) (ms : MemberShape) (one : p.members = [ms])
    {a b rest} (ctors : ms.ctors = a :: b :: rest) (recursive : Bool) :
    ConLeche.blockTables p p.members = some [] ∧ (ConLeche.blockCapsAt p 0 recursive).eta = false := by
  simp [one,ConLeche.blockTables,ConLeche.MemberShape.structCtor?,ConLeche.blockCapsAt,ctors,List.getD]

end VLean.AdmissionSoundness
