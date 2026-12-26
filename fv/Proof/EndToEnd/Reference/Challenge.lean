/-
The exported system loads. In the ideal game starting at the empty root,
the probability of accepting any adaptively chosen claim without a joint
con-leche model is at most q / 2^124 for any budget q of distinct permutation
pairs. The prover may submit any finite witness tree. The second theorem
retains the tighter sum bound for the same game.

Spec.EndToEnd and Spec.EndToEnd.Tree define the game and the assumptions
on extraction, key binding and the ideal permutation. Reference.System
fixes the four circuits, setup and structured consumer before sampling.

Export links checked by fv/verify.py
* crates/vlean-join/examples/export_j0_vk.rs and its kernel and link modules
  export the circuits and pins for K, L, J0 and J.
* crates/vlean-verify/examples/export_k_setup.rs and
  crates/vlean-hash/src/setup_trace.rs export the kernel setup computation.
* fv/check_k_provenance.py checks the reviewed setup and circuit inputs.

The statement concerns the structured Lean encoder and the exported
circuits. Wire parsing, Rust encoder equivalence and concrete protocol
errors are outside this challenge.
-/
import Proof.EndToEnd.Reference.System

set_option autoImplicit false
namespace VLean.EndToEnd
open scoped ENNReal
universe u

theorem production_sound :
    ∃ sys, production = some sys ∧
      ∀ (V : Type u) [ConLeche.SetTheory V] (a : Prover) (q : Nat),
        letI : MeasurableSpace (Option Claim) := ⊤
        𝒟[game sys a q] {result | ∃ c, result = some c ∧ ¬ HasModel V c} ≤ (q : ℝ≥0∞) / 2 ^ 124 := by
  sorry

theorem production_sound_sum : ∃ sys, production = some sys ∧ Soundness.{u} sys := by
  sorry

end VLean.EndToEnd
