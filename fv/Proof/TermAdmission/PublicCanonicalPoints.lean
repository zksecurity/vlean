import Proof.TermAdmission.Auxiliary
import Proof.TermAdmission.PublicHistoryFold

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetTheory

theorem CanonicalAuxiliary.publicPoints {V : Type _} [SetTheory V] (base : CanonicalAuxiliary V)
    {xs final} (hist : Admits xs final)
    (supported : ∀ p, Core.Admission.Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames → p.name ≠ quotSoundName →
      PointInstallName p.name ∨ (base.env.find? p.name).isSome)
    (soundVacant : base.env.find? quotSoundName = none) :
    SmallBasis.PublicPointExtensions V xs base.env := by
  intro prior before after p a suffix prev step s real soundPt
  by_cases sound : p.name = quotSoundName
  · have pinned : PinnedNames (.point p :: prior) (SmallBasis.auxiliaryNames xs base.env) := fun _ _ hit keep =>
      historyNamesOnPrefix hist suffix _ hit (List.mem_append_left _ keep)
    have protectedName : p.name ∈ Reserved.protectedNames := by rw [sound]; decide
    have matched : Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true := by
      cases step with | admit _ auth => exact auth protectedName
    have hit : canonical (.point p :: prior) p.index = some p.name := by
      simp [canonical,Core.Admission.Declaration.constants,List.lookup,matched]
    have member := pinned _ _ hit protectedName
    have fresh : Fresh before p.index := by cases step; assumption
    have vacant := (s.scope p.index fresh).trans
      (show base.env.find? ((SmallBasis.auxiliaryNames xs base.env).constant p.index) = none by
        rw [member,sound]; exact soundVacant)
    exact s.quotSoundExtension prev (step.nonAuto (by rw [sound]; decide)) sound member pinned vacant (soundPt sound)
  · apply pointOnHistoryExtension hist suffix s step prev (real sound)
    intro matched retain blocked
    cases hit : base.env.find? p.name with
    | none =>
      rcases blocked with existsAlready | install
      · exact (existsAlready hit).elim
      rcases List.mem_append.mp retain with prot | aux
      · have cover := supported p (suffix.subset (.head _)) prot sound
        rcases cover with ok | existsAlready
        · exact (install ok).elim
        · rw [hit] at existsAlready
          contradiction
      · obtain ⟨ci,hi⟩ := List.mem_map.mp aux
        have hci : ci.name = p.name := hi.2
        have live : (base.env.find? p.name).isSome = true := by
          rw [Env.find?,List.find?_isSome]
          exact ⟨ci,hi.1,beq_iff_eq.mpr hci⟩
        rw [hit] at live
        contradiction
    | some ci =>
      rcases ReservedPointMatches.cases_of_matches matched with old | auto
      · apply base.storedPointExtension hist suffix prev step s _ old retain hit
        intro ax ps vs nd len hv
        have resolved : (term (declarationNames (SmallBasis.auxiliaryNames xs base.env) ps) id p.type).constsResolve s.env := by
          cases step with
          | admit _ _ closed _ formed =>
            exact TermAdmission.closedCheckResolves s.model (bindParameters s.agreements ps).environment
              formed.choose_spec.1 closed.1
        rw [evaluate, eval_congr_M s.model.normalize_agree _ resolved]
        exact real sound ax ps vs nd len hv
      · -- an `autoParam` point has no stored record: the auxiliary holds none under that name
        exfalso
        have named := ReservedPointMatches.auto_name auto
        have record := (base.records _ ci hit).2
        simp [PointRecordAt, named, ReservedPointMatches.record_auto,
          ReservedPointMatches.generated_auto] at record

end VLean.TermAdmission
