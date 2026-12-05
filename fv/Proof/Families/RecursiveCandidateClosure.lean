import Proof.Families.RecursiveFrame
import Proof.Families.RecursiveFields
import Proof.Families.CandidateStage
import Proof.Families.RecursiveCandidateFields
import Proof.Families.RecursiveCandidate

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Constructor checks can be interpreted at every sized candidate. Their
field bounds therefore hold before any closure of the operator is proved. -/
theorem RecursiveFrame.canonicalCandidates {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (fixed : withColumns Γ b roles = Γ)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (inj : Function.Injective n.constant) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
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
      ∀ vs, vs.length = p.lps.length → ∀ ps X, let φ := ConLeche.Level.assign d.lps vs
        FitsS (d.params φ) ps → InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∃ mF : EnvModel V EF, AgreeOn E m.M mF.M ∧ OffBase EF mF.M ∧
          CoreSoundness.Agreements ΓF.1 ΓF.2 n EF ∧
          appList (mF.M cv.name vs) ps = d.toLfp.holeVal φ ps X 0 ∧
          ∀ j : Fin member.ctors.length, d.w φ ≠ 0 →
            TeleIn (d.w φ) (d.fields φ 0 j ps (d.toLfp.holes φ ps X)) := by
  intro p cv ci EF ΓF
  obtain ⟨isorts,indices,candidates⟩ := o.candidates family fixed fc cc m n ag owners scope
    fresh freshIndices noRole ordinary off cover
  let d := BlockData.ofRun m.M p isorts
  refine ⟨isorts,indices,?_⟩
  intro vs len ps X φ fits sized
  obtain ⟨mF,agree,offF,stageF,atParams,fields⟩ := candidates vs ps X fits sized
  have different {k} (ne : ci.name ≠ k) : m.M k = mF.M k := by
    cases hit : E.find? k with
    | none => exact (off _ hit).trans (offF _ ((find?_consC_ne ne).trans hit)).symm
    | some _ => exact agree _ (by rw [hit]; rfl)
  have literals (k) (hk : k ∈ ConLeche.litGuardNames) : m.M k = mF.M k := by
    apply different
    intro eq
    have yes := List.contains_iff_mem.mpr hk
    rw [← eq,show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
    contradiction
  have away : AgreeOff EF p.memberNames m.M mF.M := by
    refine ⟨fun nm _ h => different ?_,fun _ => ⟨literals _ (by decide),literals _ (by decide)⟩,
      fun _ => ⟨literals _ (by decide),literals _ (by decide),literals _ (by decide),
        literals _ (by decide),literals _ (by decide)⟩⟩
    change [ci.name].contains nm = false at h
    simpa [ne_comm] using h
  refine ⟨mF,agree,offF,stageF,atParams,?_⟩
  intro j nz
  obtain ⟨minor,erased,_,_,recursive,_,ctor⟩ := o.constructors j
  have order : OrderedBinders (o.params ++ Expr.fvar o.motiveDepth o.motiveType :: o.minors) :=
    (orderedOfLocals o.recursor.localOrder).left.left
  let opening := Classical.choice (ctor.opening order n inj (cc _ (List.getElem_mem ..)))
  obtain ⟨_,_,check,_⟩ := ctor.formed
  have refs := closedCheckResolves mF (agreementsAtFormals (Γ := ΓF) stageF (familyFormals b.numUniverses)).environment
    check (cc _ (List.getElem_mem ..)).1
  have noVar : (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false := by
    have go (e : Expr) (h : e.fvb = 0) :
        (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    exact go _ (cc _ (List.getElem_mem ..)).1
  have mapped : (familyFormals b.numUniverses).map φ = vs :=
    map_assign_self (familyFormalsDistinct _) len
  have read : appList (mF.M cv.name ((familyFormals b.numUniverses).map φ)) ps = d.toLfp.holeVal φ ps X 0 := by
    rw [mapped]; exact atParams
  exact opening.candidateFields inj o.former.paramCount _ _ j.val (List.getElem?_eq_getElem j.isLt)
    isorts away φ ps X fits.length_eq read noVar refs ((fields j).2 nz)

end VLean.Core.Families
