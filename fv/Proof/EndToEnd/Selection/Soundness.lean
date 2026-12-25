import Proof.EndToEnd.Selection.Nested
import Proof.EndToEnd.Selection.Implicit
import Proof.EndToEnd.Selection.Schedule

/-! Soundness for the exported kernel under static circuit checks. Setup
and the recorded rows determine the source groups for nested declarations.
Filtering the admission history retains every declaration reached by the claim. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core.Admission TermAdmission
open K.History ReservedNames
open Selection
open J0.Encoding (logOf)
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress
universe u

variable {key : OracleCircuit}

theorem soundness_of_selection (admission : AdmissionChecks key) (checks : SupportChecks key) :
    Soundness.{u} (systemFor key) := by
  intro V _ a b
  apply game_bound a b
  intro p c seen accepted budget good
  have layout := admission.layout
  obtain ⟨pub, perm, seen', core, _, prepared, clean, encoded, derived⟩ :=
    kernelEvidence_of_experiment (kernel_shapes_of_decode layout.keys.candidate) accepted budget good
  obtain ⟨e, opening, statement⟩ := statementOpening_of_encoded encoded
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  have setup := K.History.Setup.of_run run le clean
  have header := K.ExportCore.setupLogged_of_mem_support run le
  have logged := K.AxiomSets.setup_of_prepared prepared
  have signed := K.AxiomSets.Union.empty_signed_of_run run le
  change Derived key (pub.setup.params .K) perm seen' core at derived
  obtain ⟨_, order⟩ := (K.derived_iff_scheduled layout.keys layout.core clean header
    prepared.exportsLogged).mp derived
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨ids, _, retain, named, linked, extended, allowed, free⟩ :=
    assignment_with_permissions key setup replay
  have rules := rules_of_setup admission setup replay extended named linked retain
  have env : SelectionSetup key _ _ ids := ⟨layout,setup,rules,allowed,_,replay,extended⟩
  obtain ⟨ds, Γ, kept, Δ, full, selected, used, bound, archive⟩ :=
    Selection.target env checks.toChecks logged signed order opening statement
      (fun bound _ _ _ _ => family_rows env checks logged signed (nested_replay env logged))
  have reached := dependencies_located selected env checks.toChecks full archive used statement
  obtain ⟨ρ, eq, fixed, matched⟩ :=
    archive.matching selected env checks.toChecks full free used statement reached
  exact matched.hasModel V eq fixed ρ.injective

end VLean.EndToEnd

#print axioms VLean.EndToEnd.soundness_of_selection
