import Proof.EndToEnd.Opening.Setup

/-! A successful accumulator opening produces the corresponding logged hashes and path. -/

set_option autoImplicit false
namespace VLean.EndToEnd

open J0.Encoding (logOf unpack)

private theorem absorb_of_foldlM {p : Equiv.Perm Block} {blocks : List Digest}
    {initial out : Digest} {start finish seen : Finset Block}
    (h : (out, finish) ∈ support
      ((simulateQ (forward p) (blocks.foldlM compress initial)).run start))
    (le : finish ⊆ seen) :
    J0.Absorb (logOf p seen) (unpack initial) (blocks.map unpack) (unpack out) := by
  induction blocks generalizing initial start with
  | nil =>
    rw [List.foldlM_nil, mem_support_forward_pure_iff] at h
    obtain ⟨rfl, _⟩ := h
    exact .done
  | cons block rest ih =>
    rw [List.foldlM_cons, mem_support_forward_bind_iff] at h
    obtain ⟨next, mid, step, tail⟩ := h
    exact .step (compress_logged_of_mem_support step
      ((simulateQ_forward_subset tail).trans le)) (ih tail)

private theorem node_of_mem_support {p : Equiv.Perm Block} {pub : Public}
    {left right out : Digest} {start finish seen : Finset Block}
    (h : (out, finish) ∈ support ((simulateQ (forward p)
      (compress pub.node left >>= fun mid => compress mid right)).run start))
    (le : finish ⊆ seen)
    (nodeLogged : J0.Call.mk J0.zero (J0.header J0.nodeTag) (unpack pub.node) ∈ logOf p seen) :
    J0.Node (logOf p seen) (unpack left) (unpack right) (unpack out) := by
  obtain ⟨mid, afterFirst, first, second⟩ := mem_support_forward_bind_iff.mp h
  exact .step nodeLogged (.step (compress_logged_of_mem_support first
    ((simulateQ_forward_subset second).trans le))
    (.step (compress_logged_of_mem_support second le) .done))

/-- The supported path fold logs a NODE for each submitted step in order.
A true direction bit makes the running digest the right child. -/
theorem openPath_fold_of_mem_support {p : Equiv.Perm Block} {pub : Public}
    {path : List (Bool × Digest)} {initial root : Digest} {start finish seen : Finset Block}
    (h : (root, finish) ∈ support ((simulateQ (forward p)
      (path.foldlM (fun x (right, sibling) => do
        let (a, b) := if right then (sibling, x) else (x, sibling)
        compress (← compress pub.node a) b) initial)).run start))
    (le : finish ⊆ seen)
    (nodeLogged : J0.Call.mk J0.zero (J0.header J0.nodeTag) (unpack pub.node) ∈ logOf p seen) :
    J0.Fold (logOf p seen) (unpack initial)
      (path.map fun (right, sibling) => ⟨right, unpack sibling⟩) (unpack root) := by
  induction path generalizing initial start with
  | nil =>
    rw [List.foldlM_nil, mem_support_forward_pure_iff] at h
    obtain ⟨rfl, _⟩ := h
    exact .done
  | cons step rest ih =>
    rw [List.foldlM_cons, mem_support_forward_bind_iff] at h
    obtain ⟨parent, afterLevel, level, tail⟩ := h
    have tailFold := ih tail
    have afterLevelToSeen := (simulateQ_forward_subset tail).trans le
    rcases step with ⟨right, sibling⟩
    cases right with
    | false => exact .left (node_of_mem_support level afterLevelToSeen nodeLogged) tailFold
    | true => exact .right (node_of_mem_support level afterLevelToSeen nodeLogged) tailFold

/-- A successful opening checks all three bound-set conditions, logs AXSET
from the submitted addresses and CORE from the statement, and puts that CORE
under the returned root. These facts hold in any superset of the final log. -/
theorem openRoot_of_mem_support {p : Equiv.Perm Block} {pub : Public} {s : Statement}
    {o : Opening} {root : Digest} {start finish seen : Finset Block}
    (h : (some root, finish) ∈ support ((simulateQ (forward p) (openRoot pub s o)).run start))
    (le : finish ⊆ seen)
    (nodeLogged : J0.Call.mk J0.zero (J0.header J0.nodeTag) (unpack pub.node) ∈ logOf p seen) :
    o.bound.length ≤ 3 ∧
    (∀ a ∈ o.bound, a ∈ s.allowed) ∧
    o.bound.Pairwise (fun a b => a.toList < b.toList) ∧
    ∃ (ax core : Digest),
      J0.Absorb (logOf p seen) J0.zero
        ((80 :: Swirl.ofNat o.bound.length :: List.replicate 6 0) :: o.bound.map unpack)
        (unpack ax) ∧
      J0.Hash (logOf p seen) 81 [unpack s.address, unpack s.info, unpack ax] (unpack core) ∧
      J0.Under (logOf p seen) (unpack core) (unpack root) := by
  unfold openRoot at h
  split at h
  · rename_i policy
    obtain ⟨axHeader, afterAxHeader, hAxHeader, h⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨ax, afterAx, hAx, h⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨coreHeader, afterCoreHeader, hCoreHeader, h⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨core, afterCore, hCore, h⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨leafHeader, afterLeafHeader, hLeafHeader, h⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨leaf, afterLeaf, hLeaf, h⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨out, afterPath, hPath, h⟩ := mem_support_forward_bind_iff.mp h
    obtain ⟨outEq, rfl⟩ := mem_support_forward_pure_iff.mp h
    have outEq' := Option.some.inj outEq
    subst out
    have afterLeafToSeen := (simulateQ_forward_subset hPath).trans le
    have afterLeafHeaderToSeen := (simulateQ_forward_subset hLeaf).trans afterLeafToSeen
    have afterCoreToSeen := (simulateQ_forward_subset hLeafHeader).trans afterLeafHeaderToSeen
    have afterCoreHeaderToSeen := (simulateQ_forward_subset hCore).trans afterCoreToSeen
    have afterAxToSeen := (simulateQ_forward_subset hCoreHeader).trans afterCoreHeaderToSeen
    have afterAxHeaderToSeen := (simulateQ_forward_subset hAx).trans afterAxToSeen
    simp only [Bool.and_eq_true, decide_eq_true_eq] at policy
    refine ⟨policy.1.1, ?_, policy.2, ax, core, ?_, ?_, ?_⟩
    · intro a ha
      exact List.contains_iff_mem.mp (List.all_eq_true.mp policy.1.2 a ha)
    · exact .step (header_logged_of_mem_support hAxHeader afterAxHeaderToSeen)
        (absorb_of_foldlM hAx afterAxToSeen)
    · exact .step (header_zeroSize_logged_of_mem_support hCoreHeader afterCoreHeaderToSeen)
        (absorb_of_foldlM hCore afterCoreToSeen)
    · refine ⟨unpack leaf, _, ?_, openPath_fold_of_mem_support hPath le nodeLogged⟩
      exact .step (header_zeroSize_logged_of_mem_support hLeafHeader afterLeafHeaderToSeen)
        (.step (compress_logged_of_mem_support hLeaf afterLeafToSeen) .done)
  · cases (mem_support_forward_pure_iff.mp h).1

end VLean.EndToEnd
