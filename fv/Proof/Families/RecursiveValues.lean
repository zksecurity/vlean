import Proof.Families.RecursiveRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The datum facts used to read recursive constructor values. Fibres are
accessible through a general small bound, and field smallness is only
required at sized candidates. -/
structure RecursiveDatumRead {p : ConLeche.BlockShape} (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) : Prop where
  localLv : (BlockData.ofRun M p isorts).LvLocal
  indices : let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)
  accessible : let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B
  resultFit : let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ fs,
      FitsS (d.fields φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) fs →
      FitsS (d.ids c φ ps) (d.resIdx φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)) fs)
  small : let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X,
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
      ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X))

theorem RecursiveFrame.datumRead {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (isorts : List (List ConLeche.Level))
    (rows : ∀ j : Fin member.ctors.length, RecursiveConstructorAt (o.shape n) j E M M' isorts)
    (former : M' (n.constant member.former.index) = (BlockData.ofRun M (o.shape n) isorts).formerLeaf 0)
    (agree : AgreeOff E (o.shape n).memberNames M M')
    (localLv : (BlockData.ofRun M (o.shape n) isorts).LvLocal)
    (idx : let d := BlockData.ofRun M (o.shape n) isorts
      ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps))
    (accessible : let d := BlockData.ofRun M (o.shape n) isorts
      ∀ φ ps, FitsS (d.params φ) ps → ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B)
    (small : let d := BlockData.ofRun M (o.shape n) isorts
      ∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X,
        InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X))) :
    RecursiveDatumRead (p := o.shape n) M isorts := by
  let p := o.shape n
  have zero {c : Nat} (h : c < p.k) : c = 0 := by change c < 1 at h; omega
  have len : (blkMem p 0).ctors.length = member.ctors.length := by
    change (member.ctors.map _).length = _; simp
  have formerAt (c) (hc : c < p.k) : M' (p.memberNames.getD c .anonymous) = (BlockData.ofRun M p isorts).formerLeaf c := by
    obtain rfl := zero hc
    exact former
  refine ⟨localLv,idx,accessible,?_,small⟩
  dsimp only
  intro φ ps hp c hc j hj fs hfs
  obtain rfl := zero hc
  let r := rows ⟨j,len ▸ hj⟩
  exact (r.toRecursiveStoredCrest.read hc isorts agree localLv formerAt r.noVar r.refs r.typed r.params
    φ ps hp fs hfs).1

theorem RecursiveConstructorAt.value {p : ConLeche.BlockShape} {j : Nat} {E : ConLeche.Env}
    {M M' : ConLeche.Name → List Nat → V} {isorts : List (List ConLeche.Level)}
    (r : RecursiveConstructorAt p j E M M' isorts)
    (hc : 0 < p.k) (hj : j < (blkMem p 0).ctors.length)
    (q : RecursiveDatumRead (p := p) M isorts) (off : AgreeOff E p.memberNames M M')
    (former : ∀ c, c < p.k → M' (p.memberNames.getD c .anonymous) = (BlockData.ofRun M p isorts).formerLeaf c) :
    ∀ vals, (BlockData.ofRun M p isorts).ctorLeaf 0 j vals ∈ˢ
      evalS M' (ConLeche.Level.assign p.lps vals) (blkCtor p 0 j).1.type :=
  r.toRecursiveStoredCrest.denotation hc hj isorts off q.localLv former r.noVar r.refs r.params
    (fun φ ps hp fs hf => q.resultFit φ ps hp 0 hc j hj fs hf)
    q.indices q.accessible q.resultFit q.small

end VLean.Core.Families
