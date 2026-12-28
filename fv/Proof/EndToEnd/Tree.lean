import Proof.EndToEnd.CircuitExecution
import Spec.EndToEnd.Tree

/-! Successful tree checks furnish local SWIRL witnesses connected by the
checker's recursive verification boundary. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl

/-- The parent's cache selects a pinned checked key. An unknown source
must fit one of the allowed public-value frames and avoid every allowed
pinned pair of cache and pre-hash. -/
def ChildCompatible (cs : Circuits) (s : Setup) (parent : Kind) (cache : Digest)
    (child : Export) : Prop :=
  match child.source with
  | .checked k => k ∈ childKeys parent ∧ cache = (s.pin k).cache
  | .other h =>
    (∃ k ∈ childKeys parent, (cs.get k).circuit.matchesPublicValues child.publicValues = true) ∧
    ∀ k ∈ childKeys parent, ¬ (cache = (s.pin k).cache ∧ h = (s.pin k).preHash)

theorem compatible_eq_true_iff (cs : Circuits) (s : Setup) (parent : Kind)
    (cache : Digest) (child : Export) :
    compatible cs s parent cache child = true ↔ ChildCompatible cs s parent cache child := by
  cases h : child.source with
  | checked k => simp [compatible, ChildCompatible, h]
  | other preHash =>
    simp [compatible, ChildCompatible, h, List.any_eq_true]

/-- Every checked parent uses the recursive circuit of its indicated key,
on the actual ordered child exports. -/
structure ParentChecked (p : Equiv.Perm Block) (seen : Finset Block)
    (cs : Circuits) (pub : Public) (key : Kind) (cache : Digest) (w : Witness)
    (children : List Export) : Prop where
  compatible : ∀ child ∈ children, ChildCompatible cs pub.setup key cache child
  recursive : ∃ c, cs.parentCircuit key = some c ∧
    RecursiveChecked p seen c (pub.setup.params key)
      (children.map (fun x => x.child pub.setup)) w

theorem ParentChecked.mono {p : Equiv.Perm Block} {seen seen' : Finset Block}
    {cs : Circuits} {pub : Public} {key : Kind} {cache : Digest} {w : Witness}
    {children : List Export} (h : ParentChecked p seen cs pub key cache w children)
    (le : seen ⊆ seen') : ParentChecked p seen' cs pub key cache w children := by
  obtain ⟨c, circuit, recursive⟩ := h.recursive
  exact ⟨h.compatible, c, circuit, recursive.mono le⟩

theorem checkParent_of_mem_support {p : Equiv.Perm Block} {cs : Circuits} {pub : Public}
    {key : Kind} {cache : Digest} {w : Witness} {children : List Export}
    {s s' : Finset Block} {out : Export}
    (h : (some out, s') ∈ support
      ((simulateQ (forward p) (checkParent cs pub key cache w children)).run s)) :
    out = ⟨.checked key, some cache, w.publicValues⟩ ∧
    ParentChecked p s' cs pub key cache w children := by
  unfold checkParent at h
  split at h
  · rename_i c circuit
    split at h
    · rename_i compatible
      obtain ⟨accepted, mid, recursive, finish⟩ := mem_support_forward_bind_iff.mp h
      cases accepted with
      | false => simp at finish
      | true =>
        obtain ⟨exportEq, rfl⟩ := mem_support_forward_pure_iff.mp finish
        refine ⟨Option.some.inj exportEq, ⟨?_, c, circuit, checkRecursive_of_mem_support recursive⟩⟩
        intro child hc
        exact (compatible_eq_true_iff _ _ _ _ _).mp (List.all_eq_true.mp compatible child hc)
    · simp at h
  · simp at h

/-- The successful exports of the frozen tree checker. Unknown subtrees
supply their transcript data. Their parent enforces the frame and pin tests. -/
inductive TreeChecked (p : Equiv.Perm Block) (seen : Finset Block)
    (cs : Circuits) (pub : Public) : Tree → Export → Prop where
  | other (h : Digest) (cache : Option Digest) (values : List (Array F)) :
      TreeChecked p seen cs pub (.other h cache values) ⟨.other h, cache, values⟩
  | kernel {w : Witness} (requests : w.requests = [])
      (rows : RowsChecked p seen cs.kernel (pub.setup.params .K) w []) :
      TreeChecked p seen cs pub (.kernel w) ⟨.checked .K, none, w.publicValues⟩
  | unary {key : Kind} {cache : Digest} {w : Witness} {a : Tree} {x : Export}
      (child : TreeChecked p seen cs pub a x)
      (parent : ParentChecked p seen cs pub key cache w [x]) :
      TreeChecked p seen cs pub (.unary key cache w a) ⟨.checked key, some cache, w.publicValues⟩
  | binary {key : Kind} {cache : Digest} {w : Witness} {a b : Tree} {x y : Export}
      (join : key = .J0 ∨ key = .J)
      (left : TreeChecked p seen cs pub a x) (right : TreeChecked p seen cs pub b y)
      (parent : ParentChecked p seen cs pub key cache w [x, y]) :
      TreeChecked p seen cs pub (.binary key cache w a b) ⟨.checked key, some cache, w.publicValues⟩

theorem TreeChecked.mono {p : Equiv.Perm Block} {seen seen' : Finset Block}
    {cs : Circuits} {pub : Public} {t : Tree} {out : Export}
    (h : TreeChecked p seen cs pub t out) (le : seen ⊆ seen') :
    TreeChecked p seen' cs pub t out := by
  induction h with
  | other h cache values => exact .other h cache values
  | kernel requests rows => exact .kernel requests (rows.mono le)
  | unary _ parent ih => exact .unary ih (parent.mono le)
  | binary join _ _ parent ihLeft ihRight => exact .binary join ihLeft ihRight (parent.mono le)

/-- Successful checking extracts row witnesses at every checked node.
All their provider inputs occur in the final exposure log. -/
theorem checkTree_of_mem_support {p : Equiv.Perm Block} {cs : Circuits} {pub : Public}
    {t : Tree} {s s' : Finset Block} {out : Export}
    (h : (some out, s') ∈ support ((simulateQ (forward p) (checkTree cs pub t)).run s)) :
    s ⊆ s' ∧ TreeChecked p s' cs pub t out := by
  refine ⟨simulateQ_forward_subset h, ?_⟩
  induction t generalizing s s' out with
  | other preHash cache values =>
    rw [checkTree, mem_support_forward_pure_iff, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .other preHash cache values
  | kernel w =>
    rw [checkTree, mem_support_forward_bind_iff] at h
    obtain ⟨accepted, mid, circuit, finish⟩ := h
    cases accepted with
    | false => simp at finish
    | true =>
      obtain ⟨exportEq, rfl⟩ := mem_support_forward_pure_iff.mp finish
      cases Option.some.inj exportEq
      obtain ⟨requests, rows⟩ := checkCircuit_of_mem_support circuit
      exact .kernel requests rows
  | unary key cache w a ih =>
    rw [checkTree, mem_support_forward_bind_iff] at h
    obtain ⟨child, mid, checked, finish⟩ := h
    cases child with
    | none => simp at finish
    | some x =>
      obtain ⟨rfl, parent⟩ := checkParent_of_mem_support finish
      exact .unary ((ih checked).mono (simulateQ_forward_subset finish)) parent
  | binary key cache w a b ihLeft ihRight =>
    rw [checkTree] at h
    split at h
    · rename_i join
      obtain ⟨left, mid, checkedLeft, h⟩ := mem_support_forward_bind_iff.mp h
      cases left with
      | none => simp at h
      | some x =>
        obtain ⟨right, last, checkedRight, finish⟩ := mem_support_forward_bind_iff.mp h
        cases right with
        | none => simp at finish
        | some y =>
          obtain ⟨rfl, parent⟩ := checkParent_of_mem_support finish
          have lastSubset := simulateQ_forward_subset finish
          have midSubset := (simulateQ_forward_subset checkedRight).trans lastSubset
          exact .binary (by simpa using join) ((ihLeft checkedLeft).mono midSubset)
            ((ihRight checkedRight).mono lastSubset) parent
    · simp at h

end VLean.EndToEnd
