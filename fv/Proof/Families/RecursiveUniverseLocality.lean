import Proof.Families.RecursiveFrame
import Proof.Families.DatumLevels

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Universe locality follows from the actual stored constructor types
and holds for every choice of index-sort bounds. -/
theorem RecursiveFrame.datumLevels {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) : (BlockData.ofRun M (o.shape n) isorts).LvLocal := by
  let p := o.shape n
  have zero {c : Nat} (hc : c < p.k) : c = 0 := by change c < 1 at hc; omega
  apply blockDatumLevels M p isorts
  · intro c hc
    obtain rfl := zero hc
    exact formalTerm_defined ..
  · intro c hc j hj
    obtain rfl := zero hc
    have bound : j < member.ctors.length := by simpa [p,RecursiveFrame.shape,singleBlock,blkMem,List.getD] using hj
    rw [o.ctorAt n ⟨j,bound⟩]
    apply templateLevels
    change exprLpb member.ctors[j].type ≤ (familyFormals b.numUniverses).length
    simpa [familyFormals] using (cc member.ctors[j] (List.getElem_mem bound)).2.2
  · exact formalLevel_defined _ _

/-- Accessibility depends only on the tuple space and the constructor
fit relation. This transports a bound between equal universe readings. -/
theorem fitAccCongr {V : Type _} [ConLeche.SetTheory V] (D : LfpDatum V)
    (φ ψ : ConLeche.Name → Nat) (ps : List V) (B : V)
    (gradeEq : D.w φ = D.w ψ) (indices : D.idx φ ps = D.idx ψ ps)
    (fits : ∀ X t c j fs, D.HFits φ ps X t c j fs ↔ D.HFits ψ ps X t c j fs) :
    D.FitAcc φ ps B → D.FitAcc ψ ps B := by
  intro accessible X sized c bound t j fs fit
  have sized' : InTupleSpace (D.w φ) D.N (D.idx φ ps) X := by rwa [gradeEq,indices]
  obtain ⟨A,g,included,tracked,supported⟩ := accessible X sized' c bound t j fs ((fits X t c j fs).mpr fit)
  refine ⟨A,g,included,?_,?_⟩
  · simpa only [indices] using tracked
  · intro Y sizedY trackedY
    apply (fits Y t c j fs).mp
    apply supported Y (by rwa [gradeEq,indices])
    simpa only [indices] using trackedY

theorem BlockData.LvLocal.fitAccAt {V : Type _} [ConLeche.SetTheory V] {d : BlockData V}
    (locality : d.LvLocal) (φ : ConLeche.Name → Nat) (ps : List V) (B : V) :
    d.toLfp.FitAcc (ConLeche.Level.assign d.lps (d.lps.map φ)) ps B → d.toLfp.FitAcc φ ps B := by
  let ψ := ConLeche.Level.assign d.lps (d.lps.map φ)
  obtain ⟨hw,hp,_,hi,hu,hf,hr⟩ := locality.at φ
  have indices : d.toLfp.idx ψ ps = d.toLfp.idx φ ps := by
    funext c
    change towerSet (d.u c ψ) (d.ids c ψ ps) = towerSet (d.u c φ) (d.ids c φ ps)
    rw [hu c,hi c]
  have holes : ∀ X, d.toLfp.holes ψ ps X = d.toLfp.holes φ ps X := by
    intro X
    unfold LfpDatum.holes
    apply List.map_congr_left
    intro i _
    change lamTele (d.ids i ψ ps) (fun is => app (X i) (ptAt (d.u i ψ) (mkTower is))) =
      lamTele (d.ids i φ ps) (fun is => app (X i) (ptAt (d.u i φ) (mkTower is)))
    rw [hi i,hu i]
  apply fitAccCongr d.toLfp ψ φ ps B hw indices
  intro X t c j fs
  change (j < d.nctors c ∧ FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs ∧
      (d.resIdx ψ c j ps (d.toLfp.holes ψ ps X) fs).length = d.nIdx c ∧
      ∀ l, l < d.nIdx c → (d.resIdx ψ c j ps (d.toLfp.holes ψ ps X) fs).getD l empty = projS l t) ↔ _
  rw [hf,hr,holes X]
  rfl

theorem BlockData.LvLocal.accessibleAtAll {V : Type _} [ConLeche.SetTheory V] {d : BlockData V}
    (locality : d.LvLocal)
    (assigned : ∀ vs, vs.length = d.lps.length → ∀ ps, let φ := ConLeche.Level.assign d.lps vs
      FitsS (d.params φ) ps → ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B) :
    ∀ φ ps, FitsS (d.params φ) ps → ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B := by
  intro φ ps fit
  obtain ⟨hw,hp,_⟩ := locality.at φ
  have fits : FitsS (d.params (ConLeche.Level.assign d.lps (d.lps.map φ))) ps := by rw [hp]; exact fit
  obtain ⟨B,small,accessible⟩ := assigned (d.lps.map φ) (List.length_map ..) ps fits
  rw [hw] at small
  exact ⟨B,small,BlockData.LvLocal.fitAccAt locality φ ps B accessible⟩

theorem BlockData.LvLocal.smallAtAll {V : Type _} [ConLeche.SetTheory V] {d : BlockData V}
    (locality : d.LvLocal)
    (assigned : ∀ vs, vs.length = d.lps.length → ∀ ps, let φ := ConLeche.Level.assign d.lps vs
      FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X, InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X))) :
    ∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X,
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X → ∀ c, c < d.k → ∀ j, j < d.nctors c →
        TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X)) := by
  intro φ ps fit nz X sized c hc j hj
  let ψ := ConLeche.Level.assign d.lps (d.lps.map φ)
  obtain ⟨hw,hp,_,hi,hu,hf,_⟩ := locality.at φ
  have indexEq : d.toLfp.idx ψ ps = d.toLfp.idx φ ps := by
    funext c
    change towerSet (d.u c ψ) (d.ids c ψ ps) = towerSet (d.u c φ) (d.ids c φ ps)
    rw [hu c,hi c]
  have holesEq : d.toLfp.holes ψ ps X = d.toLfp.holes φ ps X := by
    unfold LfpDatum.holes
    apply List.map_congr_left
    intro i _
    change lamTele (d.ids i ψ ps) (fun is => app (X i) (ptAt (d.u i ψ) (mkTower is))) =
      lamTele (d.ids i φ ps) (fun is => app (X i) (ptAt (d.u i φ) (mkTower is)))
    rw [hi i,hu i]
  have fits : FitsS (d.params ψ) ps := by rw [hp]; exact fit
  have sizes : InTupleSpace (d.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X := by rw [hw,indexEq]; exact sized
  have small := assigned (d.lps.map φ) (List.length_map ..) ps fits (by rw [hw]; exact nz) X sizes c hc j hj
  rwa [hw,hf,holesEq] at small

end VLean.Core.Families
