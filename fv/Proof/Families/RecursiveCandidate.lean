import Proof.Families.RecursiveFrame
import Proof.Families.RecursiveFields
import Proof.Families.CandidateStage

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Constructor checks can be interpreted at every sized candidate. Their
field bounds therefore hold before any closure of the operator is proved. -/
theorem RecursiveFrame.candidates {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (fixed : withColumns Γ b roles = Γ)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (off : OffBase E m.M) (cover : LfpCover m []) :
    let p := o.shape n
    let cv := member.former.translate n (familyFormals b.numUniverses)
    let ci := ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt p 0 b.recursive)
    let EF := E.consC ci
    let ΓF := withTypes Γ b roles b.formers
    ∃ isorts : List (List ConLeche.Level),
      let d := BlockData.ofRun m.M p isorts
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      ∀ vs ps X, let φ := ConLeche.Level.assign d.lps vs
        FitsS (d.params φ) ps → InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∃ mF : EnvModel V EF, AgreeOn E m.M mF.M ∧ OffBase EF mF.M ∧
          CoreSoundness.Agreements ΓF.1 ΓF.2 n EF ∧
          appList (mF.M cv.name vs) ps = d.toLfp.holeVal φ ps X 0 ∧
          ∀ j : Fin member.ctors.length,
            let T := (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type
            TeleEq (teleS mF.M φ b.numParams T) (d.params φ) ∧
            (d.w φ ≠ 0 → TeleIn (d.w φ) (evalTele mF.M φ ConLeche.σ₀ member.ctors[j].numFields
              (pushList ps ConLeche.ρ₀) (piBody b.numParams T))) := by
  intro p cv ci EF ΓF
  obtain ⟨opening,ending,grade,gradeSorts⟩ := o.replay family fixed fc m ag owners scope fresh noRole
  let isorts := [[preparedLevel b n grade]]
  let d := BlockData.ofRun m.M p isorts
  refine ⟨isorts,o.bound family fc opening ending gradeSorts n m ag,?_⟩
  intro vs ps X φ fits sized
  have arity : (o.params ++ o.indices).length = b.numParams + member.numIndices := by
    rw [List.length_append,o.former.paramCount,o.former.indexCount]
  obtain ⟨ds,strip,read,_⟩ := normalizeFormer arity family.formed fc o.former.shift opening ending n m ag
  obtain ⟨mF,agree,offF,stageF,atParams⟩ := stageSelectedFormer family.single family.formed fc
    _ _ isorts ds strip n m read ag owners freshIndices noRole (fresh _ (formerEntry family.single))
    ordinary.1 ordinary.2.1 ordinary.2.2 off cover vs ps X fits sized
  have previous := transportCons (ci := ci) ag owners (fresh _ (formerEntry family.single))
  have literals (k) (hk : k ∈ ConLeche.litGuardNames) : m.M k = mF.M k := by
    have different : ci.name ≠ k := by
      intro eq
      have yes := List.contains_iff_mem.mpr hk
      rw [← eq,show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
      contradiction
    cases hit : E.find? k with
    | none => exact (off _ hit).trans (offF _ ((find?_consC_ne different).trans hit)).symm
    | some _ => exact agree _ (by rw [hit]; rfl)
  refine ⟨mF,agree,offF,stageF,atParams,?_⟩
  intro j T
  obtain ⟨minor,erased,_,_,recursive,_,ctor⟩ := o.constructors j
  have bounds := ctor.fixedPointFields family.formed o.former.shift opening o.former.sameLevel
    fc (cc _ (List.getElem_mem ..)) n m mF ag previous stageF agree literals scope φ
  rw [o.former.paramCount] at bounds
  exact ⟨bounds.1,fun nz => bounds.2 ps fits ⟨φ,nz⟩⟩

end VLean.Core.Families
