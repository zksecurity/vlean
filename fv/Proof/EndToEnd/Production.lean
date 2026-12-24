import Proof.EndToEnd.Encoder
import Proof.K.Derivation
import Proof.K.SetupLogged

/-! Instantiate the ideal experiment with the generated circuits, oracle setup,
and structured consumer. Key decoding happens before sampling. The executable
fixture checks that decoding succeeds, independently of any prover. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (logOf)
universe u
-- Keep the replay graph and parser out of definitional equality checks.
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress

def systemFor (key : Swirl.OracleCircuit) : System where
  circuits := recursiveKeys key
  setup := recursiveSetup K.setupParams
  encode := Encoder.encode
  axiomAddress := Encoder.axiomAddress

/-- Only the hash-parameterized K export is used. A decoder error is a
configuration failure, separate from rejection of a submitted witness. -/
def production : Option System := K.Generated.candidateCircuit.map systemFor

theorem Prepared.exportsLogged {pub : Public} {p : Equiv.Perm Block} {seen : Finset Block}
    (h : Prepared K.setupParams pub p seen) :
    K.Exports.SetupLogged (pub.setup.params .K) (logOf p seen) := by
  obtain ⟨_, _, run, le⟩ := h.kernelRun
  obtain ⟨node, pos, hn⟩ := K.setupParams_header85_of_mem_support run le
  obtain ⟨empty, other, he⟩ := K.setupParams_header86_of_mem_support run le
  refine ⟨node, empty, fun i => (pos i).1, ?_, fun i => (other i).1, hn, he⟩
  intro i
  rw [show 401 + 2 * i.val = 16 * 25 + 2 * i.val + 1 by omega]
  exact (pos i).2

/-- The setup, consumer opening and finite K derivation all refer to the
same permutation and the same final log. This is evidence of circuit
execution. Interpreting the derivation as term admission is a separate step. -/
def KernelEvidence (sys : System) (q : Nat) (c : Claim) : Prop :=
  ∃ (pub : Public) (p : Equiv.Perm Block) (seen : Finset Block) (core : J0.Digest),
    seen.card ≤ q ∧ Prepared K.setupParams pub p seen ∧ ¬J0.Bad (logOf p seen) ∧
    EncodedCore sys p seen c core ∧ Derived sys.circuits.kernel (pub.setup.params .K) p seen core

theorem kernelEvidence_of_experiment {key : Swirl.OracleCircuit} {a : Prover} {b : Budget}
    {p : Equiv.Perm Block} {seen : Finset Block} {c : Claim}
    (shape : key.circuit.shapes = K.Generated.shapes)
    (accepted : (some c, seen) ∈ support ((experiment (systemFor key) a b p).run ∅))
    (budget : seen.card ≤ b.pairs) (good : ¬Exposure.Bad p seen) :
    KernelEvidence (systemFor key) b.pairs c := by
  obtain ⟨pub, answer, initial, start, rfl, init, grow, run⟩ := experiment_checked accepted
  have prepared := prepared_of_mem_support (sys := systemFor key) (kernel := K.setupParams) rfl init
    (grow.trans (simulateQ_forward_subset run))
  have clean := mt (bad_log_iff p seen).mp good
  have links := linksPreserve_of_batchesPreserve shape prepared clean
    (derived_batches key (pub.setup.params .K) p seen)
  have joins := joinsPreserve_of_linksPreserve prepared.firstJoin prepared.join
    prepared.distinct prepared.headers clean links
  obtain ⟨core, encoded, derived⟩ := verify_of_mem_support (sys := systemFor key) prepared.headers clean joins run
  exact ⟨pub, p, seen, core, budget, prepared, clean, encoded, derived⟩

/-- The adaptive probability estimate up to the kernel boundary. No
assumption about the meaning of the kernel's rules is needed here. -/
theorem kernelEvidence_bound {sys : System} (loaded : production = some sys)
    (a : Prover) (b : Budget) :
    letI : MeasurableSpace (Option Claim) := ⊤
    𝒟[game sys a b] {result | ∃ c, result = some c ∧ ¬KernelEvidence sys b.pairs c} ≤
      errorBound b.pairs := by
  obtain ⟨key, decoded, rfl⟩ := Option.map_eq_some_iff.mp loaded
  exact game_bound a b fun _ _ _ =>
    kernelEvidence_of_experiment (kernel_shapes_of_decode decoded)

/-- To use the existing admission theorem it suffices to realize the
consumer's declaration and dependencies from the checked K derivation. -/
theorem soundness_of_admission {sys : System} (loaded : production = some sys)
    (certificate : TermAdmission.StringCertificate.Accepted)
    (admission : ∀ q c, KernelEvidence sys q c → AdmittedClaim c) :
    Soundness.{u} sys := by
  obtain ⟨key, decoded, rfl⟩ := Option.map_eq_some_iff.mp loaded
  intro V _ a b
  apply game_bound a b
  intro p c seen accepted budget good
  have evidence := kernelEvidence_of_experiment (kernel_shapes_of_decode decoded) accepted budget good
  exact (admission b.pairs c evidence).hasModel certificate V

end VLean.EndToEnd
