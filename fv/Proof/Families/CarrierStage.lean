import Proof.Families.RecordConstructors
import Proof.Families.StageAgreements
import Proof.Families.PrefixReferences

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

def formerInfo {ann Γ b member} (o : FormerOpening ann Γ b member) (n : Names) : ConLeche.ConstantInfo :=
  .indInfo (member.former.translate n (familyFormals b.numUniverses)) (ConLeche.blockCapsAt (o.blockShape n) 0 b.recursive)

def carrierEnv {ann Γ b member} (o : FormerOpening ann Γ b member) (n : Names) (E : ConLeche.Env) : ConLeche.Env :=
  ⟨(ctorRecords o n).reverse ++ (E.consC (formerInfo o n)).consts,E.tables⟩

/-- The parameter and field fits of the declared constructor in the model
that now stores it. The field bound also covers a zero-valued instance of a
universe-polymorphic structure. -/
structure CarrierRead {V : Type _} [ConLeche.SetTheory V] (M M' : ConLeche.Name → List Nat → V)
    (p : ConLeche.BlockShape) (j : Nat) : Prop where
  fits : let d := BlockData.ofRun M p [[]]
    let ct := blkCtor p 0 j
    ∀ φ ys, ys.length = p.nP + ct.2 →
      (FitsS (teleS M' φ ys.length ct.1.type) ys ↔ FitsS (d.params φ) (ys.take p.nP) ∧
        FitsS (d.fields φ 0 j (ys.take p.nP) (d.toLfp.holes φ (ys.take p.nP)
          (d.toLfp.carrier φ (ys.take p.nP)))) (ys.drop p.nP))
  small : let d := BlockData.ofRun M p [[]]
    (∃ η, d.w η ≠ 0) → ∀ φ ps, FitsS (d.params φ) ps → ∀ hs, TeleIn (d.w φ) (d.fields φ 0 j ps hs)

private theorem agreesAway {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} {ci : ConLeche.ConstantInfo}
    {M MF : ConLeche.Name → List Nat → V} (base : OffBase E M) (offF : OffBase (E.consC ci) MF)
    (ag : AgreeOn E M MF) {k : ConLeche.Name} (different : ci.name ≠ k) : M k = MF k := by
  cases h : E.find? k with
  | none => exact (base _ h).trans (offF _ ((find?_consC_ne different).trans h)).symm
  | some _ => exact ag _ (by rw [h]; rfl)

/-- The constructor environment contains the actual declared former, all its
constructors at their semantic leaves, and the fixed point that interprets them. -/
theorem PlainMember.carrierStage {roles ann Γ b member} (family : PlainMember roles ann Γ b member)
    (o : FormerOpening ann Γ b member) (cert : o.Certifies roles)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (inj : Function.Injective n.constant) (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ) (closure : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (base : OffBase E m.M) (cover : LfpCover m [])
    (vacant : E.find? (n.constant member.former.index) = none)
    (noRole : roles b (.former 0) = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (distinct : (member.ctors.map (fun c => n.constant c.index)).Nodup)
    (apart : ∀ c ∈ member.ctors, c.index ≠ member.former.index)
    (fresh : ∀ c ∈ member.ctors, E.find? (n.constant c.index) = none)
    (ctorNames : ∀ c ∈ member.ctors, let name := n.constant c.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.natOpName name = false ∧
        ConLeche.litGuardNames.contains name = false) :
    let p := o.blockShape n
    let d := BlockData.ofRun m.M p [[]]
    let EC := carrierEnv o n E
    ∃ out : EnvModel V EC, AgreeOn E m.M out.M ∧ out.lfpBlocks = d.toLfp :: m.lfpBlocks ∧
      OffBase EC out.M ∧ LfpCover out [] ∧ out.M (n.constant member.former.index) = d.formerLeaf 0 ∧
      ∀ j : Fin member.ctors.length, out.M (n.constant member.ctors[j].index) = ctorLeafAt d 0 j ∧
        CarrierRead m.M out.M p j := by
  intro p d EC
  let cv := member.former.translate n (familyFormals b.numUniverses)
  let ci := formerInfo o n
  let EF := E.consC ci
  obtain ⟨ds,strip,readType,visible,mF,agF,offF,covF,former,hit,lfpF⟩ :=
    family.installFormer fc o.count o.shift o.opened o.result n m ag vacant ordinary.1 ordinary.2.1
      (ConLeche.not_mem_natOpNames_of ordinary.2.2).1 (ConLeche.not_mem_natOpNames_of ordinary.2.2).2 base cover
  change EnvModel V EF at mF
  change EF.find? (n.constant member.former.index) = some ci at hit
  have previous := transportCons (ci := ci) ag owners vacant
  have formers : b.formers = [⟨member.former,.former 0,b.numUniverses⟩] := by simp [Block.formers,family.single]
  have staged : let G := withTypes Γ b roles b.formers
      CoreSoundness.Recursive.Agreements G.1 G.2 n EF := by
    apply stagedAgreements previous owners
    · intro e he u t q typed
      rw [formers,List.mem_singleton] at he; subst e
      obtain ⟨_,h,_⟩ := ag.environment.typeLookup _ _ _ _ typed
      rw [vacant] at h; contradiction
    · intro e he; rw [formers,List.mem_singleton] at he; exact he ▸ noRole
    · intro e he; rw [formers,List.mem_singleton] at he; subst e
      exact ⟨ci,hit,by simp [ci,formerInfo,Constant.translate,familyFormals,ConLeche.ConstantInfo.toConstantVal],
        familyFormalsDistinct _,rfl⟩
  have diff {k} (ne : ci.name ≠ k) : m.M k = mF.M k := agreesAway base offF agF ne
  have literals (k) (hk : k ∈ ConLeche.litGuardNames) : m.M k = mF.M k := by
    apply diff
    intro eq
    have yes := List.contains_iff_mem.mpr hk
    rw [← eq, show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
    contradiction
  have off : AgreeOff EF p.memberNames m.M mF.M := by
    refine ⟨fun nm _ h => diff ?_,fun _ => ⟨literals _ (by decide),literals _ (by decide)⟩,
      fun _ => ⟨literals _ (by decide),literals _ (by decide),literals _ (by decide),literals _ (by decide),literals _ (by decide)⟩⟩
    change [ci.name].contains nm = false at h
    simpa [ne_comm] using h
  have rows (j : Fin member.ctors.length) := FormerOpening.constructorRows family o cert fc cc n inj m mF ag previous staged agF
    literals closure off j j.isLt
  have absent (c) (hc : c ∈ member.ctors) : EF.find? (n.constant c.index) = none :=
    (find?_consC_ne (c₀ := ci) (fun eq => apart c hc (inj eq).symm)).trans (fresh c hc)
  obtain ⟨mC,agC,lfpC,offC,covC,leaves⟩ := o.installConstructors n family.indexFree cc mF m.M rows
    off former offF covF distinct absent ctorNames
  have carries (k) (hk : (E.find? k).isSome = true) : (EF.find? k).isSome = true := by
    have ne : ci.name ≠ k := by rintro rfl; change (E.find? (n.constant member.former.index)).isSome = true at hk; rw [vacant] at hk; contradiction
    rwa [show EF.find? k = E.find? k from find?_consC_ne ne]
  have res := AdmissionSoundness.closedCheckResolves m (agreementsAtFormals (Γ := Γ) ag p.lps).environment
    family.formed.choose_spec.choose_spec.1 fc.1
  obtain ⟨out,same,blocks,cov⟩ := o.recordConstructors n family.indexFree m mF rows distinct absent off
    (cv := cv) rfl hit ⟨ds,strip⟩ visible
    (fun φ => (eval_congr_M (φ := φ) agF ConLeche.ρ₀ res).symm.trans (readType φ)) former mC agC covC leaves
  refine ⟨out,?_,by rw [blocks,lfpC,lfpF],same ▸ offC,cov,?_,?_⟩
  · intro k hk; rw [same]; exact (agF _ hk).trans (agC _ (carries _ hk))
  · rw [same]; exact (agC _ (by rw [hit]; rfl)).symm.trans former
  · intro j
    refine ⟨same ▸ leaves j,?_,?_⟩
    · intro d ct φ ys len
      rw [same]
      change FitsS (evalTele mC.M φ ConLeche.σ₀ ys.length ConLeche.ρ₀ (blkCtor p 0 j).1.type) ys ↔ _
      rw [← evalTele_congr_M agC ys.length ConLeche.ρ₀ (Classical.choice (rows j)).refs]
      exact (o.ctorRead n family.indexFree cc mF m.M rows off former j).2 _ _ len
    · intro d pos φ ps hp hs
      exact (Classical.choice (rows j)).small φ ps hp pos hs

end VLean.Core.Families
