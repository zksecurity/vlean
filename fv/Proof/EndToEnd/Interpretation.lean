import Proof.EndToEnd.TheoremRow
import Proof.K.Providers

/-! Separate the deterministic kernel proof from the probability argument.
The interpretation may depend on the setup and the complete log. It must
work for every batch and every consumer reading from that log. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl
open J0.Encoding (logOf)
universe u
attribute [local irreducible] K.setupParams Encoder.encode Encoder.axiomAddress

def KernelInterpretation (key : OracleCircuit) (V : Type u) [ConLeche.SetTheory V] : Prop :=
  ∀ (pub : Public) (p : Equiv.Perm Block) (seen : Finset Block),
    Prepared K.setupParams pub p seen → ¬J0.Bad (logOf p seen) →
    ∃ valid : K.Entry → Prop,
      K.ValidProviders key (pub.setup.params .K) (logOf p seen) valid ∧
      ∀ c e, valid e → StatementOpening p seen c e → HasModel V c

theorem KernelEvidence.hasModel {key : OracleCircuit} {V : Type u} [ConLeche.SetTheory V]
    {q : Nat} {c : Claim} (h : KernelEvidence (systemFor key) q c)
    (check : K.KeyChecks key) (inventory : K.ExportCore.checkInventory key = true)
    (interpret : KernelInterpretation key V) : HasModel V c := by
  obtain ⟨pub, p, seen, core, _, prepared, good, encoded, derived⟩ := h
  obtain ⟨valid, rows, read⟩ := interpret pub p seen prepared good
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  have coreSetup := K.ExportCore.setupLogged_of_mem_support run le
  have step := rows.preserves check inventory coreSetup
  have backed := K.derived_backed check good prepared.exportsLogged step derived
  obtain ⟨e, opening, statement⟩ := statementOpening_of_encoded encoded
  exact read c e (backed.read good opening) statement

/-- Sufficient local obligations for the frozen adaptive goal. The
interpretation of K's rule rows is still required. -/
theorem soundness_of_interpretation {key : OracleCircuit}
    (check : K.KeyChecks key) (inventory : K.ExportCore.checkInventory key = true)
    (interpret : ∀ (V : Type u) [ConLeche.SetTheory V], KernelInterpretation key V) :
    Soundness.{u} (systemFor key) := by
  intro V _ a b
  apply game_bound a b
  intro p c seen accepted budget good
  have evidence := kernelEvidence_of_experiment (kernel_shapes_of_decode check.candidate)
    accepted budget good
  exact evidence.hasModel check inventory (interpret V)

end VLean.EndToEnd
