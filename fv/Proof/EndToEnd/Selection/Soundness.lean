import Proof.EndToEnd.Selection.Packages
import Proof.EndToEnd.Selection.Rename
import Proof.EndToEnd.Selection.Schedule

/-! The selected history in the production game. The two remaining issues
for nested blocks concern the group lookup and transfer of the nested
certificate. Locating consumer dependencies is separate from replay. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core.Admission TermAdmission
open K.History ReservedNames
open Selection
open J0.Encoding (logOf)
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress
universe u

variable {key : OracleCircuit}

/-- Each reachable declaration must have a typed representative in the
selected history. A family needs just one such representative. -/
def DependenciesLocated (key : OracleCircuit) : Prop :=
  ∀ {p : Equiv.Perm Block} {seen : Finset Block} {params : Array F}
    {ids ds Γ kept Δ bound c e},
    Selection ds kept Δ → SelectionSetup key params (logOf p seen) ids →
    Admitted ids (logOf p seen) ds Γ → Archive key params (logOf p seen) ids bound ds kept Δ →
    (∀ i, ids.name i ≠ ConLeche.sorryAxName) → HasType Δ (ids.slot e.address) →
    StatementOpening p seen c e → ∀ d, Encoder.Reachable c d → Located ids (logOf p seen) c Δ d

theorem soundness_of_selection (admission : AdmissionChecks key) (checks : SupportChecks key)
    (lookups : ∀ {params log}, K.History.Setup params log → ∀ ids : Assignment,
      ids.slot = Encoder.addressSlot → SourceLookups key params log ids)
    (nested : ∀ {params log ids}, SelectionSetup key params log ids →
      K.AxiomSets.SetupLogged params log → K.AxiomSets.Union.EmptySigned params →
      ∀ bound, NestedReplay key params log ids bound)
    (locate : DependenciesLocated key) :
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
  obtain ⟨ids, slots, retain, named, linked, extended, allowed, free⟩ :=
    assignment_with_permissions key setup replay
  have rules := rules_of_setup admission setup replay extended named linked retain (lookups setup ids slots)
  have env : SelectionSetup key _ _ ids := ⟨layout,setup,rules,allowed,_,replay,extended⟩
  obtain ⟨ds, Γ, kept, Δ, full, selected, used, bound, archive⟩ :=
    Selection.target env checks.toChecks logged signed order opening statement
      (fun bound _ _ _ _ => family_rows env checks logged signed (nested env logged signed bound))
  have reached := locate selected env full archive free used statement
  obtain ⟨ρ, eq, fixed, matched⟩ :=
    archive.matching selected env checks.toChecks full free used statement reached
  exact matched.hasModel V eq fixed ρ.injective

end VLean.EndToEnd

#print axioms VLean.EndToEnd.soundness_of_selection
