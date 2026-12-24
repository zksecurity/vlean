import Proof.EndToEnd.Recursion
import Proof.K.Generated
import Proof.Swirl.Tables

/-! The kernel's public boundary in L. The frame can be read even before
authentication. The extracted witness can only be used afterwards. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl

def kernelPVs (imports exports : Digest) : List (Array F) :=
  [#[], #[], imports.toArray, exports.toArray] ++ List.replicate 252 #[]

theorem kernel_shapes_of_decode {slots : Nat → Array K.SetupSlot} {key : OracleCircuit}
    (h : K.Generated.decodeCircuit slots = some key) :
    key.circuit.shapes = K.Generated.shapes := by
  simp only [K.Generated.decodeCircuit, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

private theorem match_of_shape {c : Circuit} {pvs : List (Array F)}
    {hs : List (Option Nat)} (h : checkShape c pvs hs = true) :
    c.matchesPublicValues pvs = true := by
  simp only [checkShape, Bool.and_eq_true, beq_iff_eq] at h
  have len := h.1.1.1.1.2
  have len' := h.1.1.1.2
  refine Bool.and_eq_true_iff.mpr ⟨by simpa using len.trans len', List.all_eq_true.mpr ?_⟩
  rintro ⟨s, pv⟩ mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  rw [List.zip_eq_zipWith, List.getElem?_zipWith_eq_some] at hi
  obtain ⟨_, _, si, pi, e⟩ := hi
  cases e
  have ilt := (List.getElem?_eq_some_iff.mp si).choose
  have bound : i < hs.length := by omega
  have z : (s, hs[i], pv) ∈ c.shapes.zip (hs.zip pvs) := by
    apply List.mem_of_getElem? (i := i)
    simp [List.zip_eq_zipWith, List.getElem?_zipWith, si, pi, bound]
  have ok := List.all_eq_true.mp h.1.2 _ z
  cases hh : hs[i] <;> simp [hh] at ok ⊢
  · exact .inr ok
  · exact .inl ok.2

private theorem pv_sizes {ss : List AirShape} {pvs : List (Array F)}
    (len : ss.length = pvs.length)
    (req : ∀ s ∈ ss, s.required = true ∨ s.arity = 0)
    (ok : (ss.zip pvs).all (fun (s, pv) =>
      pv.size == s.arity || (!s.required && pv.isEmpty)) = true) :
    pvs.map Array.size = ss.map AirShape.arity := by
  induction ss generalizing pvs with
  | nil => simp [List.length_eq_zero_iff.mp len.symm]
  | cons s ss ih =>
    cases pvs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ok
      refine congrArg₂ List.cons ?_ (ih (Nat.succ.inj len) (fun u hu =>
        req u (List.mem_cons_of_mem _ hu)) ok.2)
      rcases Bool.or_eq_true_iff.mp ok.1 with h | h
      · exact eq_of_beq h
      · obtain ⟨absent, empty⟩ := Bool.and_eq_true_iff.mp h
        rcases req s List.mem_cons_self with hs | hs
        · simp [hs] at absent
        · simp [Array.isEmpty_iff.mp empty, hs]

private theorem empty_pvs (pvs : List (Array F)) (n : Nat)
    (h : pvs.map Array.size = List.replicate n 0) : pvs = List.replicate n #[] := by
  induction n generalizing pvs with
  | zero => simpa using h
  | succ n ih =>
    cases pvs with
    | nil => simp [List.replicate_succ] at h
    | cons x xs =>
      simp only [List.replicate_succ, List.map_cons, List.cons.injEq] at h
      rw [Array.size_eq_zero_iff.mp h.1, ih xs h.2, List.replicate_succ]

set_option maxRecDepth 2000 in
theorem kernel_frame {key : OracleCircuit} {pvs : List (Array F)}
    (shape : key.circuit.shapes = K.Generated.shapes)
    (h : key.circuit.matchesPublicValues pvs = true) :
    ∃ imports exports, pvs = kernelPVs imports exports := by
  rw [Circuit.matchesPublicValues, shape, Bool.and_eq_true, beq_iff_eq] at h
  have req : ∀ s ∈ K.Generated.shapes, s.required = true ∨ s.arity = 0 := by
    have all : K.Generated.shapes.all (fun s => s.required || s.arity == 0) = true := by decide
    simpa using all
  have sizes := pv_sizes h.1 req h.2
  have arities : K.Generated.shapes.map AirShape.arity =
      0 :: 0 :: 8 :: 8 :: List.replicate 252 0 := by decide
  rw [arities] at sizes
  rcases pvs with _ | ⟨a, _ | ⟨b, _ | ⟨i, _ | ⟨e, rest⟩⟩⟩⟩ <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq, and_false] at sizes
  obtain ⟨a0, b0, i8, e8, tail⟩ := sizes
  exact ⟨⟨i, i8⟩, ⟨e, e8⟩, by rw [Array.size_eq_zero_iff.mp a0,
    Array.size_eq_zero_iff.mp b0, empty_pvs rest 252 tail]; rfl⟩

/-- If the link's pre-hash read agrees with the kernel key, its already
authenticated cache rules out an unrecognized child. -/
theorem kernel_witness_of_authenticated {key : OracleCircuit} {pub : Public}
    {p : Equiv.Perm Block} {seen : Finset Block} {t : Tree} {out : Export}
    (checked : TreeChecked p seen (recursiveKeys key) pub t out)
    (compatible : ChildCompatible (recursiveKeys key) pub.setup .L
      (pub.setup.pin .K).cache out)
    (auth : out.source.preHash pub.setup = (pub.setup.pin .K).preHash) :
    ∃ w, t = .kernel w ∧ out = ⟨.checked .K, none, w.publicValues⟩ ∧
      w.requests = [] ∧ RowsChecked p seen key (pub.setup.params .K) w [] := by
  cases checked with
  | other =>
    exact (compatible.2 .K List.mem_cons_self ⟨rfl, auth⟩).elim
  | kernel req rows => exact ⟨_, rfl, rfl, req, rows⟩
  | @unary k _ _ _ _ _ parent | @binary k _ _ _ _ _ _ _ _ _ parent =>
    have hk : k = .K := by simpa [childKeys] using compatible.1
    subst k
    obtain ⟨_, impossible, _⟩ := parent.recursive
    cases impossible

/-- Either source of child evidence must have exactly the public inputs
of the production K frame. This step does not use authentication. -/
theorem kernel_child_frame {key : OracleCircuit} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} {t : Tree} {out : Export}
    (shape : key.circuit.shapes = K.Generated.shapes)
    (checked : TreeChecked p seen (recursiveKeys key) pub t out)
    (compatible : ChildCompatible (recursiveKeys key) pub.setup .L
      (pub.setup.pin .K).cache out) :
    ∃ imports exports, out.publicValues = kernelPVs imports exports := by
  apply kernel_frame shape
  cases src : out.source with
  | other pre =>
    unfold ChildCompatible at compatible
    rw [src] at compatible
    obtain ⟨k, hk, ok⟩ := compatible.1
    have eq : k = .K := by simpa [childKeys] using hk
    subst k
    exact ok
  | checked k =>
    have auth : out.source.preHash pub.setup = (pub.setup.pin .K).preHash := by
      unfold ChildCompatible at compatible
      rw [src] at compatible
      have hk : k = .K := by simpa [childKeys] using compatible.1
      rw [src, hk]
      rfl
    obtain ⟨w, _, rfl, _, rows⟩ := kernel_witness_of_authenticated checked compatible auth
    obtain ⟨_, ev, _⟩ := rows.sat
    exact match_of_shape (evaluate_guard ev).1

/-- A checked link exposes one child, one actual cache and the witness that
checks this child. Its PV arrays sit at AIRs 2 and 3 of K. -/
theorem link_of_checked {key : OracleCircuit} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} {t : Tree} {out : Export} {r : J0.Roots}
    (shape : key.circuit.shapes = K.Generated.shapes)
    (checked : TreeChecked p seen (recursiveKeys key) pub t out)
    (statement : LinkStatement pub.setup out r) :
    ∃ (w : Witness) (child : Tree) (x : Export) (imports exports : Digest),
      t = .unary .L (pub.setup.pin .K).cache w child ∧
      w.publicValues = out.publicValues ∧ x.publicValues = kernelPVs imports exports ∧
      TreeChecked p seen (recursiveKeys key) pub child x ∧
      ChildCompatible (recursiveKeys key) pub.setup .L (pub.setup.pin .K).cache x ∧
      RecursiveChecked p seen L.Generated.recursiveCircuit (pub.setup.params .L)
        [x.child pub.setup] w := by
  cases checked with
  | other | kernel => cases statement.1
  | binary join => cases statement.1; simp at join
  | unary child parent =>
    cases statement.1
    have cache := Option.some.inj statement.2.1
    subst cache
    have compatible := parent.compatible _ List.mem_cons_self
    obtain ⟨imports, exports, layout⟩ := kernel_child_frame shape child compatible
    obtain ⟨c, hc, h⟩ := parent.recursive
    change some L.Generated.recursiveCircuit = some c at hc
    cases Option.some.inj hc
    exact ⟨_, _, _, imports, exports, rfl, rfl, layout, child, compatible, h⟩

end VLean.EndToEnd
