import Proof.K.Family.Seal.Members

/-! The constructor rows of a member of a staged block.

A member row starts the constructor chain of its context on bus 71 and
requests the state after its last constructor. Each constructor row requests
the state at its own index and provides the next one. The chain is a chain of
lookups, so a request has a provider but a provided state may have several
requests. The induction runs down from the requested state to the member row
that started the chain. The context holds the rank and the index of the
member, so this is the row that made the request. -/

set_option autoImplicit false
namespace VLean.K.Family.Seal
open Swirl Expressions
open LevelNorm (Member need)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- A state of a constructor chain: the context of the member, the index of
the next constructor, the axiom set so far, whether a recursive constructor
occurred, whether all are erasable, whether none has a field, and the running
digests of the specification and of the computation rules. -/
structure Progress where
  context : List F
  index : F
  axioms_ : F
  recursive : F
  erasable : F
  nullary : F
  spec : List F
  rules : List F

def Progress.message (s : Progress) : List F :=
  s.context ++ [s.index, s.axioms_, s.recursive, s.erasable, s.nullary] ++ s.spec ++ s.rules

def opening (r : Frame) : Progress :=
  ⟨valuesAt r familyContext, 0, cell r.cur 552, 0, 1, 1, valuesAt r (List.range' 512 8),
    valuesAt r (List.range' 544 8)⟩

def closing (r : Frame) : Progress :=
  ⟨valuesAt r familyContext, cell r.cur 66, cell r.cur 435, cell r.cur 406, cell r.cur 407, cell r.cur 408,
    valuesAt r (List.range' 409 8), valuesAt r (List.range' 417 8)⟩

def prior (r : Frame) : Progress :=
  ⟨valuesAt r ctorContext, cell r.cur 163, cell r.cur 497, cell r.cur 478, cell r.cur 479, cell r.cur 480,
    valuesAt r (List.range' 481 8), valuesAt r (List.range' 489 8)⟩

def next (r : Frame) : Progress :=
  ⟨valuesAt r ctorContext, 1 + cell r.cur 163, cell r.cur 570,
    cell r.cur 160 + cell r.cur 478 + cell r.cur 566 * (-1), cell r.cur 567, cell r.cur 568,
    valuesAt r (List.range' 514 8), valuesAt r (List.range' 556 8)⟩

private theorem message_inj {s t : Progress} (length : s.context.length = t.context.length)
    (spec : s.spec.length = t.spec.length) (h : s.message = t.message) : s = t := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := s
  obtain ⟨_, _, _, _, _, _, _, _⟩ := t
  simp only [Progress.message, List.append_assoc] at h
  have both := List.append_inj h length
  have rest := both.2
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
  obtain ⟨h1, h2, h3, h4, h5, tails⟩ := rest
  have ends := List.append_inj tails spec
  simp only [Progress.mk.injEq]
  exact ⟨both.1, h1, h2, h3, h4, h5, ends⟩

/-- A unit request of this state. -/
def Requested (events : List Event) (x : Progress) : Prop := ((71, x.message), (1 : F)) ∈ events

theorem member_requests {j : Nat} {r : Frame} (h : Row key params pvs traces events member j r) :
    Requested events (closing r) := by
  have sent := h.active.send (it := need 0 71 ctorsEnd) (by decide)
  have live : cell r.cur 0 = 1 := h.active.live
  simp only [emit, need, total, live] at sent
  exact sent

theorem ctor_requests {j : Nat} {r : Frame} (h : Row key params pvs traces events ctor j r) :
    Requested events (prior r) := by
  have sent := h.active.send (it := need 1 71 ctorTake) (by decide)
  have live : cell r.cur 1 = 1 := h.active.live
  simp only [emit, need, total, live] at sent
  exact sent

/-- A requested state is the first state of a member or the next state of a
constructor. -/
theorem Requested.origin {x : Progress} (h : Requested events x)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (length : x.context.length = 31) (spec : x.spec.length = 8) :
    (∃ j r, Row key params pvs traces events member j r ∧ x = opening r) ∨
      ∃ j r, Row key params pvs traces events ctor j r ∧ x = next r := by
  obtain ⟨m, among, j, r, row, msg⟩ :=
    row_of_request batch checked (members := [start, ctor]) (by simp [buses]) (by decide) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · exact .inl ⟨j, r, row.as rfl rfl rfl rfl rfl, message_inj (t := opening r) length spec msg.symm⟩
  · exact .inr ⟨j, r, row, message_inj (t := next r) length spec msg.symm⟩

theorem ordinal_bound {j : Nat} {r : Frame} (h : Row key params pvs traces events ctor j r) :
    (cell r.cur 163).val < 2 ^ 28 :=
  h.active.natBound (by decide)

/-- Constructor rows that lead from the state `x` to the state `y`, in order. -/
inductive Chain (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (x : Progress) :
    List (Nat × Frame) → Progress → Prop
  | nil : Chain key params pvs traces events x [] x
  | snoc {ks : List (Nat × Frame)} {j : Nat} {r : Frame}
      (before : Chain key params pvs traces events x ks (prior r))
      (row : Row key params pvs traces events ctor j r) :
      Chain key params pvs traces events x (ks ++ [(j, r)]) (next r)

/-- Every requested state is reached from the first state of a member. -/
theorem chain_of_requested (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Progress} (length : x.context.length = 31)
    (spec : x.spec.length = 8) (h : Requested events x) :
    ∃ j r ks, Row key params pvs traces events member j r ∧
      Chain key params pvs traces events (opening r) ks x := by
  induction v : x.index.val generalizing x with
  | zero =>
    rcases h.origin batch checked length spec with ⟨j, r, row, rfl⟩ | ⟨j, r, row, rfl⟩
    · exact ⟨j, r, [], row, .nil⟩
    · have := valAddOne (ordinal_bound row)
      rw [show 1 + cell r.cur 163 = (next r).index from rfl, v] at this
      omega
  | succ n ih =>
    rcases h.origin batch checked length spec with ⟨j, r, row, rfl⟩ | ⟨j, r, row, rfl⟩
    · exact absurd v (by simp [opening])
    · have := valAddOne (ordinal_bound row)
      rw [show 1 + cell r.cur 163 = (next r).index from rfl] at this
      obtain ⟨j', r', ks, start_, chain⟩ := ih (x := prior r) rfl rfl (ctor_requests row)
        (show (cell r.cur 163).val = n by omega)
      exact ⟨j', r', _, start_, chain.snoc row⟩

theorem Chain.context {x y : Progress} {ks : List (Nat × Frame)}
    (h : Chain key params pvs traces events x ks y) : y.context = x.context := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => exact ih

theorem Chain.index {x y : Progress} {ks : List (Nat × Frame)}
    (h : Chain key params pvs traces events x ks y) (zero : x.index = 0) : y.index.val = ks.length := by
  induction h with
  | nil => simp [zero]
  | snoc _ row ih =>
    rw [List.length_append]
    exact (valAddOne (ordinal_bound row)).trans (congrArg (· + 1) ih)

/-- The rows of a chain have the member's context and consecutive indices. -/
theorem Chain.at {x y : Progress} {ks : List (Nat × Frame)}
    (h : Chain key params pvs traces events x ks y) (zero : x.index = 0) {i j : Nat} {r : Frame}
    (at_ : ks[i]? = some (j, r)) :
    Row key params pvs traces events ctor j r ∧ (cell r.cur 163).val = i ∧
      valuesAt r ctorContext = x.context := by
  induction h with
  | nil => simp at at_
  | @snoc ks j' r' before row ih =>
    by_cases lt : i < ks.length
    · rw [List.getElem?_append_left lt] at at_
      exact ih at_
    · have eq : i = ks.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst eq
      simp only [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at at_
      obtain ⟨rfl, rfl⟩ := at_
      exact ⟨row, before.index zero, before.context⟩

/-- The rows of two members with the same context are the same row. -/
theorem member_of_context (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j j' : Nat} {r r' : Frame}
    (h : Row key params pvs traces events member j r) (h' : Row key params pvs traces events member j' r')
    (same : valuesAt r familyContext = valuesAt r' familyContext) : j = j' ∧ r = r' :=
  member_unique batch checked h h'
    (Option.some.inj (congrArg (fun x : List F => x[21]?) same))
    (Option.some.inj (congrArg (fun x : List F => x[8]?) same))

/-- The constructor rows of a member, one for each index below the length of
its constructor array. -/
structure Constructors (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (r : Frame) (ks : List (Nat × Frame)) : Prop where
  chain : Chain key params pvs traces events (opening r) ks (closing r)
  length : ks.length = (cell r.cur 66).val

theorem constructors_of_member (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (row : Row key params pvs traces events member j r) :
    ∃ ks, Constructors key params pvs traces events r ks := by
  obtain ⟨j', r', ks, row', chain⟩ := chain_of_requested batch checked rfl rfl (member_requests row)
  obtain ⟨rfl, rfl⟩ := member_of_context batch checked row row' chain.context
  exact ⟨ks, chain, (chain.index rfl).symm⟩

/-- Every constructor row belongs to one member row, which has the same context. -/
theorem member_of_ctor (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (row : Row key params pvs traces events ctor j r) :
    ∃ j' r', Row key params pvs traces events member j' r' ∧
      valuesAt r' familyContext = valuesAt r ctorContext ∧
      ∀ {i m}, Row key params pvs traces events member i m → cell m.cur 372 = cell r.cur 424 →
        cell m.cur 89 = cell r.cur 148 → i = j' ∧ m = r' := by
  have sent := row.active.request (bus := 70) (message := ctorContext.map c) (by decide)
  obtain ⟨m, among, j', r', row', msg⟩ :=
    row_of_request batch checked (members := [member]) (by simp [buses]) (by decide) sent
  simp only [List.mem_singleton] at among
  subst among
  have same : valuesAt r' familyContext = valuesAt r ctorContext := msg
  refine ⟨j', r', row', same, fun other rank index => member_unique batch checked other row' ?_ ?_⟩
  · exact rank.trans (Option.some.inj (congrArg (fun x : List F => x[21]?) same)).symm
  · exact index.trans (Option.some.inj (congrArg (fun x : List F => x[8]?) same)).symm

end VLean.K.Family.Seal
