import Proof.Families.MutualFormerBounds
import Proof.Families.RecursiveUniverseLocality

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The normalized formers and stored constructors use only the common
universe parameters, for every choice of index-sort bounds. -/
theorem MutualFamily.datumLevels {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (closed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) : (BlockData.ofRun M (family.shape n) isorts).LvLocal := by
  let p := family.shape n
  apply blockDatumLevels M p isorts
  · intro c hc
    have bound : c < b.members.length := by rwa [family.shape_k] at hc
    rw [(family.shape_member n ⟨c,bound⟩).1,family.shape_lps]
    exact formalTerm_defined ..
  · intro c hc j hj
    have bound : c < b.members.length := by rwa [family.shape_k] at hc
    have memAt := mutualBlock_memberAt b n (family.normalized n) p.resSort ⟨c,bound⟩
    change blkMem p c = _ at memAt
    have ctorBound : j < b.members[c].ctors.length := by simpa only [memAt,List.length_map,Fin.getElem_fin] using hj
    have hit := mutualBlock_ctorAt b n (family.normalized n) p.resSort ⟨c,bound⟩ ⟨j,ctorBound⟩
    change blkCtor p c j = _ at hit
    rw [hit,family.shape_lps]
    apply templateLevels
    change exprLpb b.members[c].ctors[j].type ≤ (familyFormals b.numUniverses).length
    simpa [familyFormals] using (closed _ (List.getElem_mem bound) _ (List.getElem_mem ctorBound)).2.2
  · rw [family.shape_lps]
    exact formalLevel_defined _ _

end VLean.Core.Families
