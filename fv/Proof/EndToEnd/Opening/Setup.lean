import Proof.EndToEnd.Execution
import Proof.J0.Game

/-! Recover logged compression calls and the two public setup constants. -/

set_option autoImplicit false
namespace VLean.EndToEnd

open J0.Encoding (call logOf mem_logOf unpack)

theorem compress_run (p : Equiv.Perm Block) (left right : Digest) (seen : Finset Block) :
    (simulateQ (forward p) (compress left right)).run seen =
      pure (Vector.zipWith (· + ·) (p (left, right)).1 left, insert (left, right) seen) := by
  simp only [compress, raw, simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind,
    forward_run, pure_bind, simulateQ_pure, StateT.run_pure]

/-- Every compression in a supported execution is present in any later log. -/
theorem compress_logged_of_mem_support {p : Equiv.Perm Block} {left right out : Digest}
    {start finish seen : Finset Block}
    (h : (out, finish) ∈ support ((simulateQ (forward p) (compress left right)).run start))
    (le : finish ⊆ seen) :
    J0.Call.mk (unpack left) (unpack right) (unpack out) ∈ logOf p seen := by
  rw [compress_run, mem_support_pure_iff, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine (mem_logOf _ _ _).mpr ⟨(left, right), le (Finset.mem_insert_self _ _), ?_⟩
  simp [call, unpack, Vector.toList_zipWith]

theorem header_logged_of_mem_support {p : Equiv.Perm Block} {tag size : Swirl.F}
    {out : Digest} {start finish seen : Finset Block}
    (h : (out, finish) ∈ support ((simulateQ (forward p) (header tag size)).run start))
    (le : finish ⊆ seen) :
    J0.Call.mk J0.zero (tag :: size :: List.replicate 6 0) (unpack out) ∈ logOf p seen := by
  exact compress_logged_of_mem_support h le

theorem header_zeroSize_logged_of_mem_support {p : Equiv.Perm Block} {tag : Swirl.F}
    {out : Digest} {start finish seen : Finset Block}
    (h : (out, finish) ∈ support ((simulateQ (forward p) (header tag)).run start))
    (le : finish ⊆ seen) :
    J0.Call.mk J0.zero (J0.header tag) (unpack out) ∈ logOf p seen :=
  header_logged_of_mem_support h le

/-- Successful setup supplies both J0 precomputed constants to the shared log. -/
theorem prepare_logged_of_mem_support {sys : System} {p : Equiv.Perm Block} {pub : Public}
    {start finish seen : Finset Block}
    (h : (some pub, finish) ∈ support ((simulateQ (forward p) (prepare sys)).run start))
    (le : finish ⊆ seen) :
    (J0.Setup.mk (unpack pub.node) (unpack pub.empty)).Logged (logOf p seen) := by
  unfold prepare at h
  obtain ⟨node, afterNode, hNode, h⟩ := mem_support_forward_bind_iff.mp h
  obtain ⟨empty, afterEmpty, hEmpty, h⟩ := mem_support_forward_bind_iff.mp h
  obtain ⟨setup, afterSetup, hSetup, h⟩ := mem_support_forward_bind_iff.mp h
  have emptyToSeen := (simulateQ_forward_subset hSetup).trans
    ((simulateQ_forward_subset h).trans le)
  cases setup with
  | none => cases (mem_support_forward_pure_iff.mp h).1
  | some setup =>
    have pubEq := Option.some.inj (mem_support_forward_pure_iff.mp h).1
    subst pub
    exact ⟨header_zeroSize_logged_of_mem_support hNode
      ((simulateQ_forward_subset hEmpty).trans emptyToSeen),
      header_zeroSize_logged_of_mem_support hEmpty emptyToSeen⟩

end VLean.EndToEnd
