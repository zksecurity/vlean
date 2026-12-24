import Proof.EndToEnd.Encoder.Term
import Proof.EndToEnd.Opening

/-! The forward execution of an encoder schedule resolves its references
and logs the complete absorption chain for each object. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder

open J0.Encoding (logOf unpack)

def Payload.resolve (digests : Array Digest) : Payload → Option Digest
  | .immediate block => some block
  | .ref i => digests[i]?

/-- All references in an entry point strictly before that entry. -/
def Preimage.Backward (step : Preimage) (position : Nat) : Prop :=
  ∀ i, Payload.ref i ∈ step.payload → i < position

def Schedule.WellFormed (schedule : Schedule) : Prop :=
  schedule.size = schedule.reversed.length ∧
  ∀ (i : Nat) (step : Preimage), schedule.reversed.reverse[i]? = some step → step.Backward i

/-- At this position the complete payload resolves in order, and the log
contains the chain from zero through the header and every payload block. -/
def EntryLogged (log : J0.Log) (digests : Array Digest) (position : Nat)
    (step : Preimage) : Prop :=
  ∃ (blocks : List Digest) (out : Digest),
    step.payload.mapM (Payload.resolve digests) = some blocks ∧
    digests[position]? = some out ∧
    J0.Absorb log J0.zero (unpack step.header :: blocks.map unpack) (unpack out)

private theorem resolve_payload {digests : Array Digest} {payload : List Payload}
    (bounds : ∀ i, Payload.ref i ∈ payload → i < digests.size) :
    payload.mapM (Payload.resolve digests) =
      some (payload.map fun item => (item.resolve digests).getD zero) := by
  induction payload with
  | nil => rfl
  | cons item rest ih =>
    rw [List.mapM_cons, ih (fun i hi => bounds i (List.mem_cons_of_mem _ hi))]
    have present : ∃ block, item.resolve digests = some block := by
      cases item with
      | immediate block => exact ⟨block, rfl⟩
      | ref i =>
        have hi := bounds i (List.mem_cons_self ..)
        exact ⟨digests[i], by simp [Payload.resolve, Array.getElem?_eq_getElem hi]⟩
    obtain ⟨block, resolved⟩ := present
    simp [resolved]

private theorem resolve_payload_extend {before after : Array Digest} {payload : List Payload}
    (keep : ∀ i, i < before.size → after[i]? = before[i]?)
    (bounds : ∀ i, Payload.ref i ∈ payload → i < before.size) :
    payload.mapM (Payload.resolve after) = payload.mapM (Payload.resolve before) := by
  induction payload with
  | nil => rfl
  | cons item rest ih =>
    have head : item.resolve after = item.resolve before := by
      cases item with
      | immediate => rfl
      | ref i => exact keep i (bounds i (List.mem_cons_self ..))
    rw [List.mapM_cons, List.mapM_cons, head,
      ih (fun i hi => bounds i (List.mem_cons_of_mem _ hi))]

private theorem absorb_payload {p : Equiv.Perm Block} {blocks : List Digest}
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

theorem executeObject_logged {p : Equiv.Perm Block} {start finish seen : Finset Block}
    {digests : Array Digest} {step : Preimage} {out : Digest}
    (h : (out, finish) ∈ support
      ((simulateQ (forward p) (executeObject digests step)).run start))
    (le : finish ⊆ seen) (bounds : step.Backward digests.size) :
    ∃ blocks, step.payload.mapM (Payload.resolve digests) = some blocks ∧
      J0.Absorb (logOf p seen) J0.zero (unpack step.header :: blocks.map unpack) (unpack out) := by
  obtain ⟨initial, mid, headerCall, tail⟩ := mem_support_forward_bind_iff.mp h
  let block := fun item : Payload => (item.resolve digests).getD zero
  have eq : (step.payload.foldlM (fun acc item => compress acc (match item with
      | .immediate block => block
      | .ref i => digests[i]?.getD zero)) initial) =
      (step.payload.map block).foldlM compress initial := by
    rw [List.foldlM_map]
    congr 1
    funext acc item
    cases item <;> rfl
  erw [eq] at tail
  exact ⟨_, resolve_payload bounds, .step (compress_logged_of_mem_support headerCall
    ((simulateQ_forward_subset tail).trans le)) (absorb_payload tail le)⟩

private theorem execute_fold_logged {p : Equiv.Perm Block} {start finish seen : Finset Block}
    {steps : List Preimage} {initial digests : Array Digest}
    (h : (digests, finish) ∈ support ((simulateQ (forward p)
      (steps.foldlM (fun ds step => do return ds.push (← executeObject ds step)) initial)).run start))
    (le : finish ⊆ seen)
    (bounds : ∀ (i : Nat) (step : Preimage), steps[i]? = some step → step.Backward (initial.size + i)) :
    digests.size = initial.size + steps.length ∧
    (∀ i, i < initial.size → digests[i]? = initial[i]?) ∧
    ∀ (i : Nat) (step : Preimage), steps[i]? = some step → EntryLogged (logOf p seen) digests (initial.size + i) step := by
  induction steps generalizing initial start with
  | nil =>
    rw [List.foldlM_nil, mem_support_forward_pure_iff] at h
    obtain ⟨rfl, _⟩ := h
    simp
  | cons step rest ih =>
    rw [List.foldlM_cons, mem_support_forward_bind_iff] at h
    obtain ⟨next, mid, first, tail⟩ := h
    obtain ⟨out, afterObject, objectRun, pushed⟩ := mem_support_forward_bind_iff.mp first
    obtain ⟨rfl, rfl⟩ := mem_support_forward_pure_iff.mp pushed
    have headBounds : step.Backward initial.size := by simpa using bounds 0 step rfl
    have restBounds (i : Nat) (item : Preimage) (atIndex : rest[i]? = some item) :
        item.Backward ((initial.push out).size + i) := by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using bounds (i + 1) item atIndex
    obtain ⟨size, keep, logged⟩ := ih tail restBounds
    have keepInitial (i : Nat) (hi : i < initial.size) : digests[i]? = initial[i]? := by
      rw [keep i (by simpa using Nat.lt_succ_of_lt hi), Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using size, keepInitial, ?_⟩
    intro i item atIndex
    cases i with
    | zero =>
      have same : step = item := Option.some.inj atIndex
      subst item
      obtain ⟨blocks, resolved, absorb⟩ := executeObject_logged objectRun
        ((simulateQ_forward_subset tail).trans le) headBounds
      refine ⟨blocks, out, (resolve_payload_extend keepInitial headBounds).trans resolved, ?_, absorb⟩
      rw [Nat.add_zero, keep _ (by simp), Array.getElem?_push_size]
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using logged i item atIndex

/-- Execute all objects in schedule order, keeping the resolved payload and
the actual digest at each index in the final array. -/
theorem execute_logged {p : Equiv.Perm Block} {start finish seen : Finset Block}
    {schedule : Schedule} {digests : Array Digest}
    (h : (digests, finish) ∈ support
      ((simulateQ (forward p) (execute schedule)).run start))
    (le : finish ⊆ seen) (wf : schedule.WellFormed) :
    digests.size = schedule.size ∧
    ∀ (i : Nat) (step : Preimage), schedule.reversed.reverse[i]? = some step →
      EntryLogged (logOf p seen) digests i step := by
  have bounds (i : Nat) (step : Preimage)
      (atIndex : schedule.reversed.reverse[i]? = some step) :
      step.Backward ((#[] : Array Digest).size + i) := by
    simpa using wf.2 i step atIndex
  obtain ⟨size, _, logged⟩ := execute_fold_logged h le bounds
  exact ⟨by simpa [wf.1] using size, by simpa using logged⟩

end VLean.EndToEnd.Encoder
