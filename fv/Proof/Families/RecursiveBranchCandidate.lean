import Proof.Families.RecursiveBranchData
import Proof.Families.RecursiveCarrier

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Re-read the same selected constructor branch at any sized candidate
and universe assignment. The datum's index bounds need not be reselected. -/
theorem RecursiveBranchReadout.candidate {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {n : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o n j)
    (family : RecursiveMember roles ann Γ b member)
    (opening : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (ending : Reduces Γ o.terminal (.sort o.result))
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env} (m : EnvModel V E)
    (ag : Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (fresh : E.find? (n.constant member.former.index) = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (off : OffBase E m.M) (cover : LfpCover m [])
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V)
    (fit : let d := BlockData.ofRun m.M (o.shape n) isorts; FitsS (d.params φ) ps)
    (sized : let d := BlockData.ofRun m.M (o.shape n) isorts
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X) :
    Nonempty (RecursiveCandidateReading branch.readout.toRecursiveOpening m.M
      (preparedFormer b n member.former.type (o.params ++ o.indices) o.result)
      (preparedLevel b n o.result) isorts φ ps X) := by
  let d := BlockData.ofRun m.M (o.shape n) isorts
  let vs := d.lps.map φ
  let ψ := ConLeche.Level.assign d.lps vs
  let cv := member.former.translate n (familyFormals b.numUniverses)
  let ci := ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)
  let EF := E.consC ci
  let ΓF := withTypes Γ b roles b.formers
  obtain ⟨gradeEq,paramsEq,_,indicesEq,sortsEq,_,_⟩ := (o.datumLevels cc n m.M isorts).at φ
  have indexEq : d.toLfp.idx ψ ps = d.toLfp.idx φ ps := by
    funext c
    change towerSet (d.u c ψ) (d.ids c ψ ps) = towerSet (d.u c φ) (d.ids c φ ps)
    rw [sortsEq c,indicesEq c]
  have headEq : d.toLfp.holeVal ψ ps X 0 = d.toLfp.holeVal φ ps X 0 := by
    change lamTele (d.ids 0 ψ ps) (fun is => app (X 0) (ptAt (d.u 0 ψ) (mkTower is))) = _
    rw [indicesEq 0,sortsEq 0]
    rfl
  have parameterFit : FitsS (d.pars 0 ψ) ps := by
    change FitsS (d.params ψ) ps
    rw [paramsEq]; exact fit
  have sizes : InTupleSpace (d.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X := by
    rw [gradeEq,indexEq]; exact sized
  have arity : (o.params ++ o.indices).length = b.numParams+member.numIndices := by
    rw [List.length_append,o.former.paramCount,o.former.indexCount]
  obtain ⟨ds,strip,read,_⟩ := normalizeFormer arity family.formed fc o.former.shift opening ending n m ag
  obtain ⟨mF,agree,offF,stageF,atParams⟩ := stageSelectedFormer family.single family.formed fc
    _ _ isorts ds strip n m read ag owners freshIndices noRole fresh
    ordinary.1 ordinary.2.1 ordinary.2.2 off cover vs ps X parameterFit sizes
  have previous := transportCons (ci := ci) ag owners fresh
  have away (k) (absent : [n.constant member.former.index].contains k = false) : m.M k = mF.M k := by
    apply agreeOutsideFormer agree off offF
    change n.constant member.former.index ≠ k
    simpa [ne_comm] using absent
  have literals (k) (hk : k ∈ ConLeche.litGuardNames) : m.M k = mF.M k := by
    apply away
    have different : ci.name ≠ k := by
      intro eq
      have yes := List.contains_iff_mem.mpr hk
      rw [← eq,show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
      contradiction
    change n.constant member.former.index ≠ k at different
    simpa [ne_comm] using different
  have atParameters : appList (mF.M cv.name ((familyFormals b.numUniverses).map φ)) ps =
      d.toLfp.holeVal φ ps X 0 := by
    exact atParams.trans headEq
  have former := formedShift fc family.formed o.former.shift n mF previous φ
  have shared := (o.former.telescope.sharedLocals mF (agreementsAtFormals (Γ := ΓF) stageF b.recFormals) former).take o.params.length
  rw [List.take_append_length] at shared
  have bounds := branch.certificate.fixedPointFields family.formed o.former.shift opening o.former.sameLevel
    fc (cc _ (List.getElem_mem ..)) n m mF ag previous stageF agree literals scope φ
  have fits : FitsS (teleS m.M φ o.params.length
      (preparedFormer b n member.former.type (o.params ++ o.indices) o.result)) ps := by
    rw [o.former.paramCount]; exact fit
  refine ⟨⟨EF,mF,stageF,formedShift (cc _ (List.getElem_mem ..)) branch.certificate.formed
    branch.readout.shift n mF stageF φ,shared,away,literals,atParameters,?_,?_⟩⟩
  · exact bounds.1.fitsS_iff.mpr fits
  · dsimp only
    intro nz
    exact bounds.2 ps fits ⟨φ,nz⟩

end VLean.Core.Families
