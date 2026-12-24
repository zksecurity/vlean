import Proof.EndToEnd.Encoding
import Proof.EndToEnd.ModelTransfer.False

/-! A modeled input which passes the production consumer before opening.
This checks only the encoding part of non-vacuity. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Encoder

theorem encode_succeeds {c : Claim} {a i : Ref} {schedule : Schedule}
    (built : claimProgram c = some ((a, i), schedule))
    (p : Equiv.Perm Block) (start : Finset Block) :
    ∃ address info finish,
      (some (address, info), finish) ∈ support ((simulateQ (forward p) (encode c)).run start) := by
  obtain ⟨_, _, _, _, _, _, aNext, size, _⟩ := claimProgram_theoremEntries built
  obtain ⟨digests, finish, eq⟩ : ∃ ds s, runForward p (execute schedule) start = (ds, s) :=
    ⟨_, _, rfl⟩
  have ran := mem_support_simulateQ_forward_iff.mpr eq.symm
  have length := (execute_logged ran (Finset.Subset.refl _) (claimProgram_wellFormed built)).1
  have ha : a < digests.size := by
    rw [length, size, aNext]
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have hi : i < digests.size := by rw [length, size]; exact Nat.lt_succ_self _
  refine ⟨digests[a], digests[i], finish, ?_⟩
  unfold encode
  rw [built]
  refine mem_support_forward_bind_iff.mpr ⟨digests, finish, ran, ?_⟩
  apply mem_support_forward_pure_iff.mpr
  simp [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem hi]

@[local cbv_eval] private theorem size_insert_empty (n : Nat) :
    ((Std.HashSet.emptyWithCapacity : Std.HashSet Nat).insert n).size = 1 := by
  simp [Std.HashSet.size_insert]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem rawFalseClaim_encodes : (claimProgram rawFalseClaim).isSome = true := by
  cbv

theorem rawFalseClaim_run (p : Equiv.Perm Block) (start : Finset Block) :
    ∃ address info finish,
      (some (address, info), finish) ∈ support
        ((simulateQ (forward p) (encode rawFalseClaim)).run start) := by
  obtain ⟨⟨⟨a, i⟩, schedule⟩, built⟩ := Option.isSome_iff_exists.mp rawFalseClaim_encodes
  exact encode_succeeds built p start

end VLean.EndToEnd
