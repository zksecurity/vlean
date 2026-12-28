import Proof.EndToEnd.Admission
import Proof.EndToEnd.Opening
import Proof.EndToEnd.Recursion
import Proof.EndToEnd.Reduction

/-! Connect the consumer's declaration and opening to the accumulator invariant
at the checked root, using one log throughout. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (logOf unpack compressed)
universe u

theorem bad_log_iff (p : Equiv.Perm Block) (seen : Finset Block) :
    J0.Bad (logOf p seen) ↔ Exposure.Bad p seen := by
  have eq (x : Block) : compressed p x = Exposure.digest p x := by
    rw [← J0.Encoding.pack_unpack (Exposure.digest p x)]
    unfold compressed
    congr 1
    simp [J0.Encoding.call, unpack, Exposure.digest, Vector.toList_zipWith]
  simp only [J0.Encoding.bad_logOf_iff, eq, Exposure.Bad, J0.Encoding.zeroDigest]

/-- A core for the actual consumer encoding of the claim, with the axiom
subset submitted in the opening. The final log includes all encoding calls. -/
def EncodedCore (sys : System) (p : Equiv.Perm Block) (seen : Finset Block)
    (c : Claim) (core : J0.Digest) : Prop :=
  ∃ (start mid finish : Finset Block) (address info : Digest)
    (allowed bound : List Digest) (ax : Digest),
    (some (address, info), mid) ∈ support ((simulateQ (forward p) (sys.encode c)).run start) ∧
    (allowed, finish) ∈ support
      ((simulateQ (forward p) (c.allowed.mapM sys.axiomAddress)).run mid) ∧
    finish ⊆ seen ∧ bound.length ≤ 3 ∧ (∀ a ∈ bound, a ∈ allowed) ∧
    bound.Pairwise (fun a b => a.toList < b.toList) ∧
    J0.Absorb (logOf p seen) J0.zero
      ((80 :: Swirl.ofNat bound.length :: List.replicate 6 0) :: bound.map unpack) (unpack ax) ∧
    J0.Hash (logOf p seen) 81 [unpack address, unpack info, unpack ax] core

/-- Starting at EMPTY removes the sole premise of the root invariant.
Consequently the core opened by the consumer itself must be valid. -/
theorem verify_of_mem_support {sys : System} {pub : Public} {p : Equiv.Perm Block}
    {start seen : Finset Block} {a : Answer} {valid : J0.Digest → Prop}
    (setup : pub.joinSetup.Logged (logOf p seen)) (good : ¬J0.Bad (logOf p seen))
    (joins : JoinsPreserve sys.circuits pub p seen valid)
    (h : (true, seen) ∈ support ((simulateQ (forward p) (verify sys pub a)).run start)) :
    ∃ core, EncodedCore sys p seen a.claim core ∧ valid core := by
  unfold verify at h
  obtain ⟨encoded, mid, enc, h⟩ := mem_support_forward_bind_iff.mp h
  rcases encoded with _ | ⟨address, info⟩
  · cases (mem_support_forward_pure_iff.mp h).1
  obtain ⟨allowed, finish, perms, h⟩ := mem_support_forward_bind_iff.mp h
  have le := simulateQ_forward_subset h
  obtain ⟨out, afterTree, tree, h⟩ := mem_support_forward_bind_iff.mp h
  cases out with
  | none => cases (mem_support_forward_pure_iff.mp h).1
  | some out =>
    have checked := (checkTree_of_mem_support tree).2.mono (simulateQ_forward_subset h)
    dsimp only at h
    split at h
    · rename_i profile values rest valuesEq
      split at h
      · rename_i accepted
        obtain ⟨root, last, opening, h⟩ := mem_support_forward_bind_iff.mp h
        cases root with
        | none => cases (mem_support_forward_pure_iff.mp h).1
        | some root =>
          obtain ⟨same, rfl⟩ := mem_support_forward_pure_iff.mp h
          have same' : values = (Roots.mk pub.empty root).values := eq_of_beq same.symm
          subst values
          obtain ⟨profileOk, restOk⟩ := Bool.and_eq_true_iff.mp accepted
          have holds := joins a.tree out ⟨pub.empty, root⟩ profile rest checked valuesEq
            profileOk restOk
          obtain ⟨len, mem, order, ax, core, absorb, hash, under⟩ :=
            openRoot_of_mem_support opening Finset.Subset.rfl setup.1
          refine ⟨unpack core, ⟨start, mid, finish, address, info, allowed, a.opening.bound,
            ax, enc, perms, le, len, mem, order, absorb, hash⟩, ?_⟩
          exact holds.good_after good (.step setup.2 .done) _ under
      · cases (mem_support_forward_pure_iff.mp h).1
    · cases (mem_support_forward_pure_iff.mp h).1

end VLean.EndToEnd
