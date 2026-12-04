import Proof.Families.ConstructorDenotation
import Proof.AdmissionSoundness.SealedCarrier
import ConLeche.Model.Inductives.BlockOverride

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- Read the installed constructor's stored type at its actual parameters.
-- The same constructor telescope supplies the structure table's fit law.
theorem sealedConstructorType {s : Store} {j : Inputs s} {f : FamilyContext} {n : Names}
    {p : ConLeche.BlockShape} {c k : Nat} (hc : c < p.k) (hk : k < (blkMem p c).ctors.length)
    (fields : SealedFields s j f n p c k)
    (canonical : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c k).1.type =
      some (blkCrest p c k))
    (clear : (blkCrest p c k).nestOcc p.memberNames 0 0 = false)
    (emptyIndices : blkIdxArgs p c k = [])
    (noFvars : (blkCtor p c k).1.type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (isorts : List (List ConLeche.Level)) (agree : AgreeOff E p.memberNames M M')
    (resolves : ∀ a ∈ fields.ds, a.constsResolve E = true)
    (lvLocal : (BlockData.ofRun M p isorts).LvLocal)
    (former : ∀ i, i < p.k → M' (p.memberNames.getD i .anonymous) = (BlockData.ofRun M p isorts).formerLeaf i)
    (params : ∀ φ, TeleEq (teleS M' φ p.nP (blkCtor p c k).1.type) ((BlockData.ofRun M p isorts).params φ))
    (indexFree : ∀ i, i < p.k → (blkMem p i).nIdx = 0)
    (result : ∀ i, i < p.k → ∀ k, k < (blkMem p i).ctors.length → blkIdxArgs p i k = [])
    (domains : ∀ i, i < p.k → ∀ k, k < (blkMem p i).ctors.length → ∃ ds r,
      (blkCrest p i k).stripPis (blkCtor p i k).2 = some (ds,r) ∧ ∀ a ∈ ds, a.fvarsBelow p.nP)
    (small : ∀ φ ps, FitsS ((BlockData.ofRun M p isorts).params φ) ps →
      p.resSort.eval φ ≠ 0 → ∀ i, i < p.k → ∀ k, k < (blkMem p i).ctors.length → ∀ hs,
      TeleIn (p.resSort.eval φ) ((BlockData.ofRun M p isorts).fields φ i k ps hs)) :
    let d := BlockData.ofRun M p isorts
    (∀ vals, d.ctorLeaf c k vals ∈ˢ evalS M' (ConLeche.Level.assign p.lps vals) (blkCtor p c k).1.type) ∧
    ∀ φ ys, ys.length = p.nP + (blkCtor p c k).2 →
      (FitsS (teleS M' φ ys.length (blkCtor p c k).1.type) ys ↔
        FitsS (d.params φ) (ys.take p.nP) ∧
        FitsS (d.fields φ c k (ys.take p.nP)
          (d.toLfp.holes φ (ys.take p.nP) (d.toLfp.carrier φ (ys.take p.nP)))) (ys.drop p.nP)) := by
  exact constructorDenotation hc hk
    ⟨fields.ds,canonical,clear,emptyIndices,fields.crest,fields.domainsBelow,
      ⟨fields.B,_,fields.openParams,fields.raw⟩,fields.storedResult⟩
    noFvars isorts agree resolves lvLocal former params indexFree result domains small

end VLean.AdmissionSoundness
