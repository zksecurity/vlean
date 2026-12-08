import Proof.Families.RecursiveBranchCandidate
import Proof.Families.RecursiveRecursor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The selected recursive rows give the call condition for induction
on the recorded least fixed point, at every sized candidate below it. -/
theorem recursiveBranchesCrest {roles ann Γ b member}
    (o : RecursiveFrame roles ann Γ b member) (n : Names)
    (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o n j)
    (injective : Function.Injective n.constant)
    (closed : ∀ j : Fin member.ctors.length,
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false)
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (front : List V)
    (readings : let d := BlockData.ofRun M (o.shape n) isorts
      ∀ ps, FitsS (d.params φ) ps → ∀ j : Fin member.ctors.length, ∀ X,
        InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        Nonempty (RecursiveCandidateReading (branches j).readout.toRecursiveOpening M
          (preparedFormer b n member.former.type (o.params ++ o.indices) o.result)
          (preparedLevel b n o.result) isorts φ ps X)) :
    let d := BlockData.ofRun M (o.shape n) isorts
    GenCallCrest (TgtCls.single d.toLfp φ (fun xs => xs.take b.numParams) (fun _ => 0) (fun _ _ => True))
      1 d.toLfp φ (fun xs => xs.take b.numParams) (recursiveBranchCalls branches M φ) front := by
  intro d Y sized below c hc live t atIndex j fs fits q atCall
  obtain rfl : c = 0 := by omega
  have valid : j < member.ctors.length := by
    have bound := fits.1
    change j < (member.ctors.map _).length at bound
    simpa using bound
  let branch := branches ⟨j,valid⟩
  have listed : q ∈ branch.generated M φ (front.take b.numParams) fs := by
    simpa only [recursiveBranchCalls,ite_true,dite_eq_left valid] using atCall
  obtain ⟨info,memberAt,rfl⟩ := List.mem_map.mp listed
  have aligned := branch.aligned info memberAt
  have fieldValid : info.position < member.ctors[(⟨j,valid⟩ : Fin member.ctors.length)].numFields := by
    rw [← branch.readout.fieldCount]
    exact (List.getElem?_eq_some_iff.mp aligned.1).1
  have params : FitsS (d.params φ) (front.take b.numParams) := live.2
  obtain ⟨reading⟩ := readings _ params ⟨j,valid⟩ Y sized
  have landing := info.lands branch.readout.toRecursiveOpening injective o.former.paramCount
    branch.readout.annotationAt rfl aligned.2.2 aligned.2.1 fieldValid (closed ⟨j,valid⟩)
    M _ _ isorts φ (front.take b.numParams) fs Y params.length_eq reading sized j
    (List.getElem?_eq_getElem valid) fits.2.1
  exact ⟨Nat.zero_lt_succ _,live,Nat.zero_lt_succ _,info.position,landing.2.1,landing.2.2⟩


/-- The recursive certificate supplies its own call-landing rows;
these are not extra assumptions of the admission rule. -/
theorem RecursiveFrame.callCrest {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o n j)
    (family : RecursiveMember roles ann Γ b member)
    (opening : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (ending : Reduces Γ o.terminal (.sort o.result))
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env} (m : EnvModel V E)
    (injective : Function.Injective n.constant) (ag : Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (fresh : E.find? (n.constant member.former.index) = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (off : OffBase E m.M) (cover : LfpCover m []) (φ : ConLeche.Name → Nat) (front : List V) :
    let d := BlockData.ofRun m.M (o.shape n) isorts
    GenCallCrest (TgtCls.single d.toLfp φ (fun xs => xs.take b.numParams) (fun _ => 0) (fun _ _ => True))
      1 d.toLfp φ (fun xs => xs.take b.numParams) (recursiveBranchCalls branches m.M φ) front := by
  apply recursiveBranchesCrest o n branches injective
    (fun j => translatedNoFvar _ (cc _ (List.getElem_mem ..)).1)
  dsimp only
  intro ps fit j X sized
  exact (branches j).candidate family opening ending fc cc isorts m ag owners scope
    freshIndices noRole fresh ordinary off cover φ ps X fit sized

end VLean.Core.Families
