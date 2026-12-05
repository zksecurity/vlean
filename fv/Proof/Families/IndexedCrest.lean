import Proof.Families.IndexedConstructor
import Proof.Families.Syntax

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

structure IndexedCrest (p : ConLeche.BlockShape) (c j : Nat) where
  fields : List ConLeche.Expr
  rawIndices : List ConLeche.Expr
  canonical : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP
    (blkCtor p c j).1.type = some (blkCrest p c j)
  clear : (blkCrest p c j).nestOcc p.memberNames 0 0 = false
  crest : (blkCrest p c j).stripPis (blkCtor p c j).2 = some
    (fields,ConLeche.Expr.mkAppN (.fvar (p.nP+c) (.sort .zero)) (blkIdxArgs p c j))
  domainsBelow : ∀ a ∈ fields, a.fvarsBelow p.nP
  indicesBelow : ∀ a ∈ blkIdxArgs p c j, a.fvarsBelow p.nP
  openedFields : ∃ B endTy, ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p c j).1.type = some B ∧
    B.stripPis (blkCtor p c j).2 = some (fields,endTy)
  storedResult : ∃ bs, (blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2) = some
    (bs,ConLeche.Expr.mkAppN (.const (p.memberNames.getD c .anonymous) (p.lps.map .param))
      (ConLeche.structPsAt (blkCtor p c j).2 p.nP ++ rawIndices))
  indexCount : rawIndices.length = (blkMem p c).nIdx

theorem IndexedOpening.crest {b : Block} {member : Member} {c : Constructor} {G : Context}
    {params : List Expr} {w : Level} {n : Names} (o : IndexedOpening b member c G params w n)
    (np : params.length = b.numParams) (closed : Closed b.numUniverses c.type)
    (norm : ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (hj : member.ctors[j]? = some c) :
    Nonempty (IndexedCrest (singleBlock b member n norm result) 0 j) := by
  let p := singleBlock b member n norm result
  change Nonempty (IndexedCrest p 0 j)
  have hit : blkCtor p 0 j = (c.toConstant.translate n (familyFormals b.numUniverses),c.numFields) := by
    simp [p,singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,hj]
  have names : p.memberNames = [n.constant member.former.index] := rfl
  have nP : p.nP = params.length := np.symm
  have hL : p.lps = familyFormals b.numUniverses := rfl
  have opens : ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p 0 j).1.type = some o.openedType := by
    rw [hit,nP]; exact o.opens
  have raw : o.openedType.stripPis (blkCtor p 0 j).2 = some (o.openedFields,ConLeche.Expr.mkAppN
      (.const (p.memberNames.getD 0 .anonymous) (p.lps.map .param))
      (ConLeche.nestPhs p.nP ++ o.resultIndices)) := by
    simpa [hit,names,List.getD,nP,hL] using o.head
  have noVar : (blkCtor p 0 j).1.type.hasFvar = false := by
    rw [hit]
    have clear (e : Expr) (fv : e.fvb = 0) :
        (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    exact clear _ closed.1
  have below := (wscoped_instPisWith_phs noVar opens).fvarsBelow
  obtain ⟨ctor,head,clear,indices⟩ := parameterizedPlainCrest (by simp [names]) (c := 0) (by simp [names])
    j opens raw (by simpa only [names] using o.clearFields) (by simpa only [names] using o.clearIndices)
  refine ⟨⟨o.openedFields,o.rawIndices,ctor,clear,by simpa only [indices] using head,
    rawBelow below raw,?_,⟨_,_,opens,raw⟩,⟨o.rawBinders,?_⟩,o.storedIndexCount⟩⟩
  · rw [indices]
    have tail : (piBody (blkCtor p 0 j).2 o.openedType).fvarsBelow p.nP := Rules.fvarsBelow_piBody _ below
    rw [← stripPis_snd_eq_piBody _ raw] at tail
    have apps := ConLeche.Expr.fvarsBelow_getAppArgs _ tail
    simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append] at apps
    exact fun a ha => apps a (List.mem_append_right _ ha)
  · simpa [hit,names,List.getD,nP,hL] using o.stored

end VLean.Core.Families
