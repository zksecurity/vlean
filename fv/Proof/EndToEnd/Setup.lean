import Proof.EndToEnd.Recursion
import Proof.EndToEnd.Opening.Setup

/-! Shared setup for the exported recursive circuits. The cache and pre-hash
pairs identify the production keys at the extraction boundary. Only application
hashes, including precomputed header states, use the ideal permutation. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (logOf unpack)

abbrev KernelSetup := OracleComp forwardSpec (Option (Array Swirl.F))

def recursiveSetup (kernel : KernelSetup) (node empty : Digest) :
    OracleComp forwardSpec (Option Setup) := do
  let some params ← kernel | return none
  let link ← L.Generated.setupParams node empty
  let join := (J0.Setup.mk (unpack node) (unpack empty)).params
  return some ⟨J.Generated.concretePin, fun
    | .K => params
    | .L => link
    | .J0 | .J => join⟩

theorem concrete_preHash_injective :
    Function.Injective (fun k => (J.Generated.concretePin k).preHash) := by
  intro a b
  cases a <;> cases b <;> decide

/-- All four additional L seeds, with their positions in the parameter array. -/
def LinkParams (pub : Public) (log : J0.Log) : Prop :=
  ∃ (core leaf node empty : Digest),
    pub.setup.params .L = pub.node.toArray ++ pub.empty.toArray ++ core.toArray ++
      leaf.toArray ++ node.toArray ++ empty.toArray ∧
    ⟨J0.zero, J0.header 81, unpack core⟩ ∈ log ∧
    ⟨J0.zero, J0.header 82, unpack leaf⟩ ∈ log ∧
    ⟨J0.zero, J0.header 85, unpack node⟩ ∈ log ∧
    ⟨J0.zero, J0.header 86, unpack empty⟩ ∈ log

structure Prepared (kernel : KernelSetup) (pub : Public) (p : Equiv.Perm Block)
    (seen : Finset Block) : Prop where
  pin : pub.setup.pin = J.Generated.concretePin
  kernelRun : ∃ start finish, (some (pub.setup.params .K), finish) ∈
    support ((simulateQ (forward p) kernel).run start) ∧ finish ⊆ seen
  link : LinkParams pub (logOf p seen)
  firstJoin : pub.setup.params .J0 = pub.joinSetup.params
  join : pub.setup.params .J = pub.joinSetup.params
  headers : pub.joinSetup.Logged (logOf p seen)

theorem Prepared.distinct {kernel : KernelSetup} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} (h : Prepared kernel pub p seen) :
    Function.Injective (fun k => (pub.setup.pin k).preHash) := by
  rw [h.pin]
  exact concrete_preHash_injective

theorem prepared_of_mem_support {sys : System} {kernel : KernelSetup} {pub : Public}
    {p : Equiv.Perm Block} {initial seen : Finset Block}
    (setup : sys.setup = recursiveSetup kernel)
    (h : (some pub, initial) ∈ support ((simulateQ (forward p) (prepare sys)).run ∅))
    (le : initial ⊆ seen) : Prepared kernel pub p seen := by
  have logged := prepare_logged_of_mem_support h le
  unfold prepare at h
  obtain ⟨node, beforeEmpty, _, h⟩ := mem_support_forward_bind_iff.mp h
  obtain ⟨empty, start, _, h⟩ := mem_support_forward_bind_iff.mp h
  rw [setup] at h
  obtain ⟨result, finish, computed, h⟩ := mem_support_forward_bind_iff.mp h
  cases result with
  | none => cases (mem_support_forward_pure_iff.mp h).1
  | some result =>
    obtain ⟨hp, rfl⟩ := mem_support_forward_pure_iff.mp h
    cases Option.some.inj hp
    unfold recursiveSetup at computed
    obtain ⟨params, afterK, k, h⟩ := mem_support_forward_bind_iff.mp computed
    cases params with
    | none => cases (mem_support_forward_pure_iff.mp h).1
    | some params =>
      obtain ⟨link, afterL, l, h⟩ := mem_support_forward_bind_iff.mp h
      obtain ⟨hr, rfl⟩ := mem_support_forward_pure_iff.mp h
      cases Option.some.inj hr
      refine ⟨rfl, ⟨start, afterK, k, (simulateQ_forward_subset l).trans le⟩, ?_, rfl, rfl, logged⟩
      unfold L.Generated.setupParams at l
      obtain ⟨core, s₁, hc, l⟩ := mem_support_forward_bind_iff.mp l
      obtain ⟨leaf, s₂, hl, l⟩ := mem_support_forward_bind_iff.mp l
      obtain ⟨n, s₃, hn, l⟩ := mem_support_forward_bind_iff.mp l
      obtain ⟨e, s₄, he, l⟩ := mem_support_forward_bind_iff.mp l
      obtain ⟨rfl, rfl⟩ := mem_support_forward_pure_iff.mp l
      have le₃ := (simulateQ_forward_subset he).trans le
      have le₂ := (simulateQ_forward_subset hn).trans le₃
      have le₁ := (simulateQ_forward_subset hl).trans le₂
      exact ⟨core, leaf, n, e, rfl, header_zeroSize_logged_of_mem_support hc le₁,
        header_zeroSize_logged_of_mem_support hl le₂,
        header_zeroSize_logged_of_mem_support hn le₃,
        header_zeroSize_logged_of_mem_support he le⟩

end VLean.EndToEnd
