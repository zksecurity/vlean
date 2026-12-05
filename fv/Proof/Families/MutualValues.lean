import Proof.Families.MutualRows
import Proof.Families.RecursiveValues

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The datum facts of any block shape, given a row for every constructor of
every member. Accessibility, index universes and field smallness are inputs. -/
theorem mutualDatumRead {p : ConLeche.BlockShape} {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (isorts : List (List ConLeche.Level))
    (rows : ∀ c j, c < p.k → j < (blkMem p c).ctors.length → MutualConstructorAt p c j E M M' isorts)
    (former : ∀ c, c < p.k → M' (p.memberNames.getD c .anonymous) = (BlockData.ofRun M p isorts).formerLeaf c)
    (agree : AgreeOff E p.memberNames M M')
    (localLv : (BlockData.ofRun M p isorts).LvLocal)
    (idx : let d := BlockData.ofRun M p isorts
      ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps))
    (accessible : let d := BlockData.ofRun M p isorts
      ∀ φ ps, FitsS (d.params φ) ps → ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B)
    (small : let d := BlockData.ofRun M p isorts
      ∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X,
        InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X))) :
    RecursiveDatumRead (p := p) M isorts := by
  refine ⟨localLv,idx,accessible,?_,small⟩
  dsimp only
  intro φ ps hp c hc j hj fs hfs
  let r := rows c j hc hj
  exact (r.toRecursiveStoredCrest.read hc isorts agree localLv former r.noVar r.refs r.typed r.params
    φ ps hp fs hfs).1

/-- The constructor leaf of any member lies in its stored type. -/
theorem MutualConstructorAt.value {p : ConLeche.BlockShape} {c j : Nat} {E : ConLeche.Env}
    {M M' : ConLeche.Name → List Nat → V} {isorts : List (List ConLeche.Level)}
    (r : MutualConstructorAt p c j E M M' isorts)
    (hc : c < p.k) (hj : j < (blkMem p c).ctors.length)
    (q : RecursiveDatumRead (p := p) M isorts) (off : AgreeOff E p.memberNames M M')
    (former : ∀ c, c < p.k → M' (p.memberNames.getD c .anonymous) = (BlockData.ofRun M p isorts).formerLeaf c) :
    ∀ vals, (BlockData.ofRun M p isorts).ctorLeaf c j vals ∈ˢ
      evalS M' (ConLeche.Level.assign p.lps vals) (blkCtor p c j).1.type :=
  r.toRecursiveStoredCrest.denotation hc hj isorts off q.localLv former r.noVar r.refs r.params
    (fun φ ps hp fs hf => q.resultFit φ ps hp c hc j hj fs hf)
    q.indices q.accessible q.resultFit q.small

end VLean.Core.Families
