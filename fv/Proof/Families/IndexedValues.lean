import Proof.Families.IndexedRows
import Proof.Families.DatumLevels

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

structure IndexedDatumRead {p : ConLeche.BlockShape} (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) : Prop where
  localLv : (BlockData.ofRun M p isorts).LvLocal
  indices : let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)
  accessible : let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → d.toLfp.FitAcc φ ps empty
  resultFit : let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ fs,
      FitsS (d.fields φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) fs →
      FitsS (d.ids c φ ps) (d.resIdx φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)) fs)
  small : let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → (∃ η, d.w η ≠ 0) → ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ hs,
      TeleIn (d.w φ) (d.fields φ c j ps hs)

theorem IndexedFrame.datumRead {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (n : Names) {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (isorts : List (List ConLeche.Level))
    (rows : ∀ j : Fin member.ctors.length, IndexedConstructorAt (o.shape n) j E M M' isorts)
    (former : M' (n.constant member.former.index) = (BlockData.ofRun M (o.shape n) isorts).formerLeaf 0)
    (agree : AgreeOff E (o.shape n).memberNames M M')
    (idx : let d := BlockData.ofRun M (o.shape n) isorts
      ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) :
    IndexedDatumRead (p := o.shape n) M isorts := by
  let p := o.shape n
  let d := BlockData.ofRun M p isorts
  have zero {c : Nat} (h : c < p.k) : c = 0 := by change c < 1 at h; omega
  have len : (blkMem p 0).ctors.length = member.ctors.length := by
    change (member.ctors.map _).length = _; simp
  have localLv : d.LvLocal := by
    apply blockDatumLevels M p isorts
    · intro c hc
      obtain rfl := zero hc
      exact formalTerm_defined ..
    · intro c hc j hj
      obtain rfl := zero hc
      exact (rows ⟨j,len ▸ hj⟩).levels
    · change (formalLevel (familyFormals b.numUniverses) _).allParamsDefined _ = true
      exact formalLevel_defined _ _
  have formerAt (c) (hc : c < p.k) : M' (p.memberNames.getD c .anonymous) = d.formerLeaf c := by
    obtain rfl := zero hc
    exact former
  refine ⟨localLv,idx,?_,?_,?_⟩
  · apply nonrecursiveIndexedFitAcc M p isorts
    · intro c hc j hj
      obtain rfl := zero hc
      let r := rows ⟨j,len ▸ hj⟩
      exact ⟨_,_,r.crest,r.domainsBelow⟩
    · intro c hc j hj
      obtain rfl := zero hc
      exact (rows ⟨j,len ▸ hj⟩).indicesBelow
  · dsimp only
    intro φ ps hp c hc j hj fs hfs
    obtain rfl := zero hc
    let r := rows ⟨j,len ▸ hj⟩
    exact (r.toIndexedCrest.read hc isorts agree localLv formerAt r.noVar r.refs r.typed r.params φ ps hp fs hfs).1
  · dsimp only
    intro φ ps hp positive c hc j hj hs
    obtain rfl := zero hc
    exact (rows ⟨j,len ▸ hj⟩).small φ ps hp positive hs

theorem IndexedConstructorAt.value {p : ConLeche.BlockShape} {j : Nat} {E : ConLeche.Env}
    {M M' : ConLeche.Name → List Nat → V} {isorts : List (List ConLeche.Level)}
    (r : IndexedConstructorAt p j E M M' isorts)
    (hc : 0 < p.k) (hj : j < (blkMem p 0).ctors.length)
    (q : IndexedDatumRead (p := p) M isorts) (off : AgreeOff E p.memberNames M M')
    (former : ∀ c, c < p.k → M' (p.memberNames.getD c .anonymous) = (BlockData.ofRun M p isorts).formerLeaf c) :
    ∀ vals, (BlockData.ofRun M p isorts).ctorLeaf 0 j vals ∈ˢ
      evalS M' (ConLeche.Level.assign p.lps vals) (blkCtor p 0 j).1.type :=
  r.toIndexedCrest.denotation hc hj isorts off q.localLv former r.noVar r.refs r.params
    (fun φ ps hp fs hf => q.resultFit φ ps hp 0 hc j hj fs hf)
    q.indices (fun φ ps hp => ⟨empty,fun _ => empty_mem_tg _,q.accessible φ ps hp⟩) q.resultFit
    (fun φ ps hp grade X _ c hc j hj => q.small φ ps hp ⟨φ,grade⟩ c hc j hj _)

end VLean.Core.Families
