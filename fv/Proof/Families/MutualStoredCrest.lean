import Proof.Families.MutualResultFrames
import Proof.Families.RecursiveStoredCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The stored constructor spine of constructor `j` of member `i` of a
mutual block, in the generic form read by the fixed-point model. -/
theorem MutualOpening.storedCrest {b L i member c cl G n} (o : MutualOpening b L i member c cl G n)
    (injective : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some c) :
    Nonempty (RecursiveStoredCrest (mutualBlock b n normalized result) i j) := by
  let p := mutualBlock b n normalized result
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp o.memberAt).1
  have mem : b.members[i] = member := (List.getElem?_eq_some_iff.mp o.memberAt).2
  have hit := o.ctorHit normalized result j atCtor
  have names : p.memberNames = blockFormerNames b n := mutualBlock_memberNames b n normalized result
  have lps : p.lps = familyFormals b.numUniverses := mutualBlock_lps b n normalized result (by omega)
  have nP : p.nP = b.numParams := rfl
  obtain ⟨crest,ds,canonical,raw,clear⟩ := o.canonical injective distinct numParams
  have actual : blkCrest p i j = crest := by
    unfold blkCrest
    rw [hit,names,lps]
    change (ConLeche.nestCanonCrest (blockFormerNames b n)
      ((familyFormals b.numUniverses).map ConLeche.Level.param) b.numParams
      (c.toConstant.translate n (familyFormals b.numUniverses)).type).getD default = crest
    rw [canonical]; rfl
  have indices : blkIdxArgs p i j = o.resultIndices := by
    unfold blkIdxArgs
    rw [hit,actual,← stripPis_snd_eq_piBody c.numFields raw]
    simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append]
  have nameAt : p.memberNames.getD i .anonymous = n.constant member.former.index := by
    rw [names]; simp [blockFormerNames,List.getD_eq_getElem?_getD,o.memberAt]
  have count : (blkMem p i).nIdx = member.numIndices := by
    have := mutualBlock_memberAt b n normalized result ⟨i,lt⟩
    simp only [Fin.getElem_fin] at this
    rw [this]
    simp only [mem]
  refine ⟨⟨ds,o.rawIndices,?_,?_,?_,?_,?_⟩⟩
  · rw [hit,actual,names,lps,nP]; exact canonical
  · rw [actual,names]; exact clear
  · rw [hit,actual,indices,nP]; exact raw
  · refine ⟨o.rawBinders,?_⟩
    rw [hit,nameAt,lps,nP]
    change (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams+c.numFields) = some (o.rawBinders,
        ConLeche.Expr.mkAppN (.const (n.constant member.former.index)
          ((familyFormals b.numUniverses).map ConLeche.Level.param))
          (ConLeche.structPsAt c.numFields b.numParams ++ o.rawIndices))
    rw [← numParams]
    exact o.stored
  · rw [count]; exact o.storedIndexCount

end VLean.Core.Families
