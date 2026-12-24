import Proof.EndToEnd.Prelude
import Proof.EndToEnd.TheoremRow
import Proof.EndToEnd.ModelTransfer

/-! The end-to-end reductions use a model of the bundled prelude proved
by the specification checker. Keep this expensive proof out of circuit
modules that only manipulate rows or reason about the oracle game. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (logOf)
universe u

/-- The remaining deterministic obligations concern the circuit invariant
and the interpretation of a core for the consumer's precise encoding. -/
theorem soundness_of_recursion {sys : System}
    (invariant : ∀ (pub : Public) (p : Equiv.Perm Block) (initial seen : Finset Block),
      (some pub, initial) ∈ support ((simulateQ (forward p) (prepare sys)).run ∅) →
      initial ⊆ seen → pub.joinSetup.Logged (logOf p seen) → ¬J0.Bad (logOf p seen) →
      ∃ valid, JoinsPreserve sys.circuits pub p seen valid ∧
        ∀ c core, EncodedCore sys p seen c core → valid core → AdmittedClaim c) :
    Soundness.{u} sys := by
  apply soundness_of_acceptance
  intro V _ p pub answer initial start seen prepared growth verified good
  have le := growth.trans (simulateQ_forward_subset verified)
  have setup := prepare_logged_of_mem_support prepared le
  have clean := mt (bad_log_iff p seen).mp good
  obtain ⟨valid, joins, admit⟩ := invariant pub p initial seen prepared le setup clean
  obtain ⟨core, encoded, ok⟩ := verify_of_mem_support setup clean joins verified
  exact (admit answer.claim core encoded ok).hasModel V

/-- The probability, recursive verification, native closure, and opening
arguments are independent of how the kernel establishes admission. -/
theorem soundness_of_kernel {sys : System} {key : Swirl.OracleCircuit} {setup : KernelSetup}
    (circuits : sys.circuits = recursiveKeys key) (init : sys.setup = recursiveSetup setup)
    (shape : key.circuit.shapes = K.Generated.shapes)
    (admission : ∀ (pub : Public) (p : Equiv.Perm Block) (seen : Finset Block),
      Prepared setup pub p seen → ¬J0.Bad (logOf p seen) →
      ∀ c core, EncodedCore sys p seen c core →
        Derived key (pub.setup.params .K) p seen core → AdmittedClaim c) :
    Soundness.{u} sys := by
  apply soundness_of_recursion
  intro pub p initial seen h le _ good
  have prepared := prepared_of_mem_support init h le
  refine ⟨_, ?_, admission pub p seen prepared good⟩
  rw [circuits]
  exact joinsPreserve_of_linksPreserve prepared.firstJoin prepared.join prepared.distinct
    prepared.headers good
    (linksPreserve_of_batchesPreserve shape prepared good (derived_batches _ _ _ _))

attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress

/-- To use the existing admission theorem it suffices to realize the
consumer's declaration and dependencies from the checked K derivation. -/
theorem soundness_of_admission {sys : System} (loaded : production = some sys)
    (admission : ∀ q c, KernelEvidence sys q c → AdmittedClaim c) :
    Soundness.{u} sys := by
  obtain ⟨key, decoded, rfl⟩ := Option.map_eq_some_iff.mp loaded
  intro V _ a b
  apply game_bound a b
  intro p c seen accepted budget good
  have evidence := kernelEvidence_of_experiment (kernel_shapes_of_decode decoded) accepted budget good
  exact (admission b.pairs c evidence).hasModel V

open ConLeche Core.Admission TermAdmission TermAdmission.PublicRename

/-- An injective renaming (such as a permutation that renames auxiliary
names and fixes the public ones) works for any history model. -/
theorem MatchedAdmittedClaim.hasModel {names : Name → Name} {c : Claim}
    (admitted : MatchedAdmittedClaim names c)
    (V : Type _) [SetTheory V]
    (eqFixed : names eqName = eqName) (litFixed : LitFixed names)
    (injective : Function.Injective names) :
    HasModel V c := by
  obtain ⟨Γ, h, standard, matching⟩ := admitted
  obtain ⟨model, modeled⟩ := Prelude.soundnessStandard V Γ h standard
  exact HasModel.of_matchedHistory modeled matching eqFixed litFixed
    (fun _ _ same => congrArg model (injective same))

/-- The deterministic obligation applies to one live theorem row. The
same name map must transport the target and its entire context. -/
theorem soundness_of_matched_admission {key : Swirl.OracleCircuit}
    (check : AdmissionKey key)
    (history : ∀ q c, TheoremRow key q c → ∃ names : Name → Name,
      MatchedAdmittedClaim names c ∧ names eqName = eqName ∧ LitFixed names ∧
        Function.Injective names) :
    Soundness.{u} (systemFor key) := by
  intro V _ a b
  apply game_bound a b
  intro p c seen accepted budget good
  have evidence := kernelEvidence_of_experiment (kernel_shapes_of_decode check.candidate)
    accepted budget good
  obtain ⟨_, admitted, fixed, literals, injective⟩ :=
    history _ _ (theoremRow_of_kernelEvidence check evidence)
  exact admitted.hasModel V fixed literals injective

end VLean.EndToEnd
