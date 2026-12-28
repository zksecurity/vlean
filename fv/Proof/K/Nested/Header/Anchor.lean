import Proof.K.Nested.Header.Sites
import Proof.K.Nested.Header.Inventory

/-! One header row for each first rank.

The header row requests its anchor `block, first, q`. The publication row
provides it once and provides the admission of rank `q` once. The interface
roots request every rank at most once, because their ranks increase along
the trace. Two admission spans that share their first rank are the same
span, so `first` determines `block` and `q`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Header
open Swirl Expressions
open LevelNorm (Member need)
open Judgment.Normal (Active)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Row `j` of AIR 242, selected for the member `m`. -/
structure Row (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (m : Member) (j : Nat) (r : Frame) : Prop where
  place : ∃ a, RowAt key pvs traces 242 j a r
  active : Active params events m r

theorem Row.frame_eq {m m' : Member} {j : Nat} {r r' : Frame}
    (h : Row key params pvs traces events m j r) (h' : Row key params pvs traces events m' j r') :
    r = r' := by
  obtain ⟨_, h⟩ := h.place
  obtain ⟨_, h'⟩ := h'.place
  exact (h.unique h').2

theorem Row.emits {m : Member} {j n : Nat} {r : Frame} {it : Interaction}
    (h : Row key params pvs traces events m j r)
    (check : (key.circuit.airs[242]?).any (fun a => decide (a.interactions[n]? = some it)) = true) :
    Emits key params pvs traces ⟨242, j, n⟩ (emit params r it) := by
  obtain ⟨a, at_⟩ := h.place
  rw [at_.1, Option.any_some, decide_eq_true_eq] at check
  exact ⟨a, r, it, at_, check, rfl⟩

/-- A selected row carries the listed polynomials, requests and bounds. -/
theorem row_of_selected (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows) {j : Nat} {a : Air} {r : Frame}
    (at_ : RowAt key pvs traces 242 j a r) (live : cell r.cur m.selector = 1) :
    Row key params pvs traces events m j r := by
  simp only [checkInventory, Bool.and_eq_true, at_.1, Option.any_some] at checked
  have content := List.all_eq_true.mp checked.1.1.1.1.2 m listed
  simp only [contains, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at content
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := content
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact ⟨⟨a, at_⟩, live, fun mem => (row_total accepted).1 _ (zeros _ mem),
    fun mem => included _ (L.row_emit accepted (reads _ mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩

/-- The selector columns of the listed rows are bits. -/
theorem selector_bit (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows) {j : Nat} {a : Air} {r : Frame}
    (at_ : RowAt key pvs traces 242 j a r) : cell r.cur m.selector = 0 ∨ cell r.cur m.selector = 1 := by
  simp only [checkInventory, Bool.and_eq_true, at_.1, Option.any_some] at checked
  have content := List.all_eq_true.mp checked.1.1.1.1.2 m listed
  simp only [contains, Bool.and_eq_true] at content
  obtain ⟨out, accepted, _⟩ := at_.checked batch.evaluation
  exact Range.requestCountBit_sound content.1.1.1 (row_total accepted).1

theorem single_of_check (batch : Batch key params pvs heights traces events) {bus : Nat}
    (checked : checkSingle key bus = true) : Single events bus := by
  intro e mem on
  obtain ⟨s, a, r, it, at_, itAt, rfl⟩ := emits_of_mem batch.evaluation mem
  obtain ⟨out, accepted, _⟩ := at_.checked batch.evaluation
  have zeros := (row_total accepted).1
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked a (List.mem_of_getElem? at_.1)) it
    (List.mem_of_getElem? itAt)
  change it.bus = bus at on
  simp only [on, bne_self_eq_false, Bool.false_or, singleCount, Bool.or_eq_true] at h
  change total params r it.count = 0 ∨ total params r it.count = 1 ∨ total params r it.count = -1
  rcases h with bit | negated
  · exact (Range.requestCountBit_sound bit zeros).imp_right .inl
  · split at negated
    · next e eq =>
      rw [eq]
      rcases Range.requestCountBit_sound negated zeros with off | on
      · left; simp only [total, off]; decide
      · right; right; simp only [total, on]
    · contradiction

/-- An emission is by a register of the AIR at the site, with the AIR's own identifier. -/
theorem Emits.origin (batch : Batch key params pvs heights traces events) {s : Site} {e : Event}
    (h : Emits key params pvs traces s e) : ∃ a r it, RowAt key pvs traces s.air s.row a r ∧
      a.id = s.air ∧ a ∈ key.circuit.airs ∧ (it, s.register) ∈ a.interactions.zipIdx ∧ emit params r it = e := by
  obtain ⟨a, r, it, at_, itAt, eq⟩ := h
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  exact ⟨a, r, it, at_, (HeightLimit.covers_at cover at_.1).1, List.mem_of_getElem? at_.1,
    List.mk_mem_zipIdx_iff_getElem?.mpr itAt, eq⟩

private theorem anchor_check (checked : checkInventory key = true) : checkAnchor key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.1.1.2

private theorem admission_check (checked : checkInventory key = true) : checkAdmission key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.1.2

private theorem spans_check (checked : checkInventory key = true) : Spans.checkInventory key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.2

/-- The registers of the anchor bus. -/
private theorem anchor_event (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {s : Site} {msg : List F} {m : F}
    (h : Emits key params pvs traces s ((402, msg), m)) (nonzero : m ≠ 0) :
    ∃ r, (m = 1 ∧ s = ⟨242, s.row, 50⟩ ∧ Row key params pvs traces events hdr s.row r ∧
        msg = [cell r.cur 56, cell r.cur 80, cell r.cur 167]) ∨
      (m = -1 ∧ s = ⟨242, s.row, 1807⟩ ∧ Row key params pvs traces events adm s.row r ∧
        msg = [cell r.cur 56, cell r.cur 74, cell r.cur 132]) := by
  have list := anchor_check checked
  simp only [checkAnchor, Bool.and_eq_true] at list
  obtain ⟨a, r, it, at_, id, mem, itAt, eq⟩ := h.origin batch
  have bus : it.bus = 402 := congrArg (fun e : Event => e.1.1) eq
  have route := List.all_eq_true.mp (List.all_eq_true.mp list.1.2 a mem) _ itAt
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at route
  obtain ⟨air, route⟩ := route
  obtain ⟨air', j, n⟩ := s
  simp only at id at_ route
  have : air' = 242 := id.symm.trans air
  subst this
  refine ⟨r, ?_⟩
  rcases route with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have count : cell r.cur 0 = m := congrArg Prod.snd eq
    have live := (selector_bit batch checked (m := hdr) (by simp [rows]) at_).resolve_left
      (fun z => nonzero (count.symm.trans z))
    exact .inl ⟨count.symm.trans live, rfl, row_of_selected batch checked (by simp [rows]) at_ live,
      (congrArg (fun e : Event => e.1.2) eq).symm⟩
  · have count : -cell r.cur 51 = m := congrArg Prod.snd eq
    have live := (selector_bit batch checked (m := adm) (by simp [rows]) at_).resolve_left
      (fun z => nonzero (by
        rw [← count, show cell r.cur 51 = 0 from z]
        rfl))
    exact .inr ⟨by rw [← count, show cell r.cur 51 = 1 from live], rfl,
      row_of_selected batch checked (by simp [rows]) at_ live,
      (congrArg (fun e : Event => e.1.2) eq).symm⟩

private theorem next_cur (trace : Trace) (pv : Array F) (j : Nat) (hj : j + 1 < trace.size) :
    (frameAt trace pv j).next = (frameAt trace pv (j + 1)).cur := by
  simp [frameAt, Nat.mod_eq_of_lt hj]

/-- The live interface roots have strictly increasing ranks. -/
private theorem roots_increase (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {a : Air} (airAt : key.circuit.airs[70]? = some a)
    {trace : Trace} {pv : Array F} (traceAt : traces[70]? = some (some trace)) (pvAt : pvs[a.id]? = some pv)
    {i j : Nat} (lt : i < j) (hj : j < trace.size) (live : cell (frameAt trace pv j).cur 0 = 1) :
    cell (frameAt trace pv i).cur 0 = 1 ∧
      (cell (frameAt trace pv i).cur 1).val < (cell (frameAt trace pv j).cur 1).val := by
  have list := admission_check checked
  simp only [checkAdmission, Bool.and_eq_true, airAt, Option.any_some, checkRoots,
    List.all_eq_true, List.contains_iff_mem] at list
  obtain ⟨⟨_, ⟨constraints, bound⟩, step⟩, _⟩ := list
  have checkedRow (n : Nat) (hn : n < trace.size) :=
    Range.evaluated_row batch.evaluation airAt traceAt pvAt hn
  have rank (n : Nat) (hn : n < trace.size) (on : cell (frameAt trace pv n).cur 0 = 1) :
      (cell (frameAt trace pv n).cur 1).val < 2 ^ 28 := by
    obtain ⟨_, accepted, included⟩ := checkedRow n hn
    exact (Range.split_of_row batch.bounds accepted included bound on).2
  have one (n : Nat) (hn : n + 1 < trace.size) (on : cell (frameAt trace pv (n + 1)).cur 0 = 1) :
      cell (frameAt trace pv n).cur 0 = 1 ∧
        (cell (frameAt trace pv n).cur 1).val < (cell (frameAt trace pv (n + 1)).cur 1).val := by
    obtain ⟨_, accepted, included⟩ := checkedRow n (by omega)
    have zero (e : Swirl.Expr) (mem : e ∈ rootConstraints) : total params (frameAt trace pv n) e = 0 :=
      (row_total accepted).1 e (constraints e mem)
    have transition := zero _ (List.mem_cons_self)
    have notLast : (frameAt trace pv n).last = false := by simp [frameAt, show n + 1 ≠ trace.size by omega]
    simp only [total, notLast, next_cur trace pv n hn, on] at transition
    have gate : cell (frameAt trace pv n).cur 5 = 1 := by grind
    have off := zero (.mul (.add (k 1) (.mul (c 0) (k (-1)))) (c 5)) (by simp [rootConstraints])
    simp only [total, gate] at off
    have self : cell (frameAt trace pv n).cur 0 = 1 := by grind
    have diff := (Range.split_of_row batch.bounds accepted included step gate).2
    have eq := Range.strictDifferenceMatches_sound (params := params) (r := frameAt trace pv n)
      (diff := rootStep) (left := c 1) (right := .next 1) (by decide)
    simp only [total, next_cur trace pv n hn] at eq
    exact ⟨self, (Range.lt28 (rank n (by omega) self) (rank _ hn on) diff eq).1⟩
  induction j with
  | zero => omega
  | succ n ih =>
    obtain ⟨self, less⟩ := one n hj live
    by_cases same : i = n
    · subst same
      exact ⟨self, less⟩
    · obtain ⟨on, earlier⟩ := ih (by omega) (by omega) self
      exact ⟨on, earlier.trans less⟩

/-- Each rank has at most one interface root. -/
private theorem admission_request_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {msg : List F} {s s' : Site}
    (left : Emits key params pvs traces s ((131, msg), 1))
    (right : Emits key params pvs traces s' ((131, msg), 1)) : s = s' := by
  have root : ∀ s, Emits key params pvs traces s ((131, msg), 1) →
      ∃ a trace pv, s = ⟨70, s.row, 6⟩ ∧ key.circuit.airs[70]? = some a ∧
        traces[70]? = some (some trace) ∧ pvs[a.id]? = some pv ∧ s.row < trace.size ∧
        cell (frameAt trace pv s.row).cur 0 = 1 ∧ msg = [cell (frameAt trace pv s.row).cur 1] := by
    intro s h
    have list := admission_check checked
    simp only [checkAdmission, Bool.and_eq_true] at list
    obtain ⟨a, r, it, at_, id, mem, itAt, eq⟩ := h.origin batch
    have bus : it.bus = 131 := congrArg (fun e : Event => e.1.1) eq
    have count : total params r it.count = 1 := congrArg Prod.snd eq
    have route := List.all_eq_true.mp (List.all_eq_true.mp list.1.1.2 a mem) _ itAt
    simp only [bus, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at route
    obtain ⟨air, j, n⟩ := s
    simp only at id at_ route
    rcases route with ⟨⟨air', rfl⟩, rfl⟩ | negated
    · have : air = 70 := id.symm.trans air'
      subst this
      obtain ⟨airAt, trace, pv, traceAt, pvAt, hj, rfl⟩ := at_
      exact ⟨a, trace, pv, rfl, airAt, traceAt, pvAt, hj, count,
        (congrArg (fun e : Event => e.1.2) eq).symm⟩
    · split at negated
      · next e same =>
        obtain ⟨_, accepted, _⟩ := at_.checked batch.evaluation
        rw [same] at count
        rcases Range.requestCountBit_sound negated (row_total accepted).1 with off | on
        · simp only [total, off] at count
          exact absurd count (by decide)
        · simp only [total, on] at count
          exact absurd count (by decide)
      · contradiction
  obtain ⟨a, trace, pv, eq, airAt, traceAt, pvAt, hj, live, msgEq⟩ := root s left
  obtain ⟨a', trace', pv', eq', airAt', traceAt', pvAt', hj', live', msgEq'⟩ := root s' right
  cases Option.some.inj (airAt.symm.trans airAt')
  cases Option.some.inj (Option.some.inj (traceAt.symm.trans traceAt'))
  cases Option.some.inj (pvAt.symm.trans pvAt')
  have same : cell (frameAt trace pv s.row).cur 1 = cell (frameAt trace pv s'.row).cur 1 :=
    List.head_eq_of_cons_eq (msgEq.symm.trans msgEq')
  have increase {i j : Nat} := roots_increase (i := i) (j := j) batch checked airAt traceAt pvAt
  rw [eq, eq']
  rcases Nat.lt_trichotomy s.row s'.row with lt | same | gt
  · have h := (increase lt hj' live').2
    rw [same] at h
    exact (Nat.lt_irrefl _ h).elim
  · rw [same]
  · have h := (increase gt hj live).2
    rw [same] at h
    exact (Nat.lt_irrefl _ h).elim

/-- One publication row for each first rank. The spans of two rows with the
same first rank meet, so the rows also share the block and the rank. -/
theorem adm_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j j' : Nat} {r r' : Frame}
    (left : Row key params pvs traces events adm j r) (right : Row key params pvs traces events adm j' r')
    (first : cell r.cur 74 = cell r'.cur 74) : j = j' := by
  have span := left.active.request (bus := 59) (message := [k 1, c 56, c 74, c 132]) (by decide)
  have span' := right.active.request (bus := 59) (message := [k 1, c 56, c 74, c 132]) (by decide)
  simp only [List.map_cons, List.map_nil, total] at span span'
  have b := Spans.staged_bounds batch (spans_check checked) span
  have b' := Spans.staged_bounds batch (spans_check checked) span'
  have rank := (Spans.intersecting_agree batch (spans_check checked) span span'
    ⟨by rw [first]; omega, by rw [← first]; omega⟩).2.2.2
  have list := admission_check checked
  simp only [checkAdmission, Bool.and_eq_true] at list
  have emitted : ∀ {j r}, Row key params pvs traces events adm j r →
      Emits key params pvs traces ⟨242, j, 1799⟩ ((131, [cell r.cur 132]), -1) := by
    intro j r row
    have h := row.emits (n := 1799) (it := admissionGive) list.2
    have live : cell r.cur 51 = 1 := row.active.live
    simpa only [emit, admissionGive, List.map_cons, List.map_nil, total, live] using h
  have one := emitted left
  have two := emitted right
  rw [rank] at one
  exact congrArg Site.row (provider_unique batch (single_of_check batch list.1.1.1) (by decide)
    (fun _ _ => admission_request_unique batch checked) one two)

/-- One header row for each first rank, and in particular for each key
`block, first`. -/
theorem hdr_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j j' : Nat} {r r' : Frame}
    (left : Row key params pvs traces events hdr j r) (right : Row key params pvs traces events hdr j' r')
    (first : cell r.cur 80 = cell r'.cur 80) : j = j' := by
  have list := anchor_check checked
  simp only [checkAnchor, Bool.and_eq_true] at list
  have single := single_of_check batch list.1.1
  have taken := list.2
  have emitted : ∀ {j r}, Row key params pvs traces events hdr j r →
      Emits key params pvs traces ⟨242, j, 50⟩
        ((402, [cell r.cur 56, cell r.cur 80, cell r.cur 167]), 1) := by
    intro j r row
    have h := row.emits (n := 50) (it := anchorTake) (by
      obtain ⟨a, at_⟩ := row.place
      rw [at_.1, Option.any_some] at taken ⊢
      exact (Bool.and_eq_true_iff.mp taken).1)
    have live : cell r.cur 0 = 1 := row.active.live
    simpa only [emit, anchorTake, List.map_cons, List.map_nil, total, live] using h
  have adms : ∀ {s s' : Site} {b b' f q q' : F}, Emits key params pvs traces s ((402, [b, f, q]), -1) →
      Emits key params pvs traces s' ((402, [b', f, q']), -1) → s = s' := by
    intro s s' b b' f q q' h h'
    obtain ⟨r, one | ⟨_, eq, row, msg⟩⟩ := anchor_event batch checked h (by decide)
    · exact absurd one.1 (by decide)
    obtain ⟨r', one | ⟨_, eq', row', msg'⟩⟩ := anchor_event batch checked h' (by decide)
    · exact absurd one.1 (by decide)
    simp only [List.cons.injEq, and_true] at msg msg'
    rw [eq, eq', adm_unique batch checked row row' (msg.2.1.symm.trans msg'.2.1)]
  have one := emitted left
  have two := emitted right
  obtain ⟨s, give⟩ := provided_of_requested batch single (by decide) one
  obtain ⟨s', give'⟩ := provided_of_requested batch single (by decide) two
  rw [← first] at give' two
  have same := adms give give'
  subst s'
  have fields : cell r.cur 56 = cell r'.cur 56 ∧ cell r.cur 167 = cell r'.cur 167 := by
    obtain ⟨_, _, _, at1, it1, eq1⟩ := give
    obtain ⟨_, _, _, at2, it2, eq2⟩ := give'
    obtain ⟨rfl, rfl⟩ := at1.unique at2
    cases Option.some.inj (it1.symm.trans it2)
    have msg := congrArg (fun e : Event => e.1.2) (eq1.symm.trans eq2)
    simp only [List.cons.injEq, and_true, true_and] at msg
    exact msg
  rw [← fields.1, ← fields.2] at two
  exact congrArg Site.row (request_unique batch single (by decide) (fun _ _ h h' => adms h h') one two)

end VLean.K.Nested.Header
