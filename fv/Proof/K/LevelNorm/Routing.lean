import Proof.K.LevelNorm.Inventory

/-! Routing of a unit request on a listed bus. A unit request balances
against the provider of a listed rule in the same evaluation. The provider's
nonzero multiplicity makes the rule's selector one, so the row satisfies the
rule's polynomials and issues its requests. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- A row of the evaluated batch on which rule `m` is selected. -/
structure Live (params : Array F) (events : List Event) (m : Member) (r : Frame) : Prop where
  listed : m ∈ members
  active : cell r.cur m.selector = 1
  zero : ∀ e ∈ m.zeros, total params r e = 0
  send : ∀ it ∈ m.reads, emit params r it ∈ events
  range : ∀ s ∈ m.splits, total params r s.gate = 1 → (total params r s.value).val < 2 ^ 28

/-- Every unit request on one of the listed buses matches the provider of a
listed rule on a row where that rule is selected. The whole message of the
request is the provider's message on that row. -/
theorem provider_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {bus : Nat} {message : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (busKind : buses.contains bus = true) (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ (m : Member) (r : Frame), Live params events m r ∧ m.bus = bus ∧
      m.message.map (total params r) = message := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have internal : bus ≠ 2 := by
    rintro rfl
    exact absurd busKind (by decide)
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balanced (Generated.event_bound layout batch.evaluation) boundaryBus
      internal sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation matched
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  rcases classify checked (List.mem_of_getElem? airAt) registered (busEq ▸ busKind) with
    bit | ⟨m, listed, idAt, rfl⟩
  · have bitCount := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = count from congrArg Prod.snd eq]
      at bitCount
    exact (bitCount.elim notZero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    obtain ⟨out', accepted', included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
    have same := Option.some.inj (accepted'.symm.trans accepted)
    subst out'
    have shape := matches_at checked listed airAt
    have off := (row_total accepted).1 m.off (m.off_mem shape)
    have nonzero : cell (frameAt trace pv j).cur m.mult ≠ 0 := by
      intro z
      apply notZero
      have countEq : -cell (frameAt trace pv j).cur m.mult = count := congrArg Prod.snd eq
      rw [z] at countEq
      exact countEq.symm
    refine ⟨m, frameAt trace pv j, ⟨listed, m.selected off nonzero, ?_, ?_, ?_⟩, busEq,
      congrArg (fun e : Event => e.1.2) eq⟩
    · intro e mem
      exact (row_total accepted).1 e (m.zero_mem shape mem)
    · intro request mem
      exact included _ (L.row_emit accepted (m.read_mem shape mem))
    · intro s mem gate
      exact (Range.split_of_row batch.bounds accepted included (m.split_mem shape mem) gate).2

section Row

variable {params : Array F} {events : List Event} {m : Member} {r : Frame}

/-- A gated polynomial of a selected member vanishes without its gate. -/
theorem Live.poly (h : Live params events m r) {e : Swirl.Expr}
    (mem : on m.selector e ∈ m.zeros) : total params r e = 0 := by
  have z := h.zero _ mem
  simpa only [on, total, h.active, Fin.one_mul] using z

theorem Live.column (h : Live params events m r) {col : Nat} {rhs : Swirl.Expr}
    (mem : eq m.selector col rhs ∈ m.zeros) : cell r.cur col = total params r rhs := by
  have z := h.poly (e := .sub (c col) rhs) mem
  simp only [total] at z
  grind

/-- A request of a selected member is a unit event of the batch. -/
theorem Live.request (h : Live params events m r) {bus : Nat} {message : List Swirl.Expr}
    (mem : need m.selector bus message ∈ m.reads) :
    ((bus, message.map (total params r)), (1 : F)) ∈ events := by
  simpa only [need, emit, total, h.active] using h.send _ mem

theorem Live.bound (h : Live params events m r) {col : Nat}
    (mem : natural m.selector col ∈ m.splits) : (cell r.cur col).val < 2 ^ 28 :=
  h.range _ mem h.active

/-- The inverse witness of a kind test whose indicator is zero. -/
theorem Live.kind_ne (h : Live params events m r) {kind ind : Nat} {tag : F}
    (mem : ∀ e ∈ notKind m.selector kind tag ind, e ∈ m.zeros) : cell r.cur kind ≠ tag := by
  have inverse := h.poly (e := .sub (.mul (.add (k (-tag)) (c kind)) (c (ind + 1)))
    (.add (k 1) (.mul (c ind) (k (-1))))) (mem _ (by simp [notKind]))
  have indicator := h.poly (e := c ind) (mem _ (by simp [notKind]))
  simp only [total] at inverse indicator
  intro same
  rw [same, indicator] at inverse
  have one : (1 : F) = 0 := by grind
  exact absurd one (by decide)

end Row

/-- What a unit read of a level record fixes about the level read at its
identifier: the constructor of its kind over the levels read at its operands. -/
inductive Shape (read : F → Level) (id kind x y : F) : Prop
  | zero (tag : kind = 0) (level : read id = .zero)
  | param (tag : kind = 1) (level : read id = .param x.val)
  | succ (tag : kind = 2) (level : read id = .succ (read x))
  | max (tag : kind = 3) (level : read id = .max (read x) (read y))
  | imax (tag : kind = 4) (level : read id = .imax (read x) (read y))

section Batch

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {m : Member} {r : Frame}

/-- A unit read of a level record names a live row of the level store,
which the reading of the checked store denotes. -/
theorem shape_of_record (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) {a : Array F} {start : Nat}
    (sent : ((4, L.cols a start 7), (1 : F)) ∈ events) :
    Shape (Levels.read traces) (cell a start) (cell a (start + 1)) (cell a (start + 2))
      (cell a (start + 3)) := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  have interprets :=
    Levels.read_interprets batch.decoded batch.stores levels batch.evaluation balance ext
  obtain ⟨row, _, fields, den⟩ := interprets.lookup batch.decoded batch.stores batch.evaluation
    balance ext (id := cell a start) (fields := L.cols a (start + 1) 6) sent
  have listed : L.cols a (start + 1) 6 = [cell a (start + 1), cell a (start + 2),
      cell a (start + 3), cell a (start + 4), cell a (start + 5), cell a (start + 6)] := rfl
  rw [listed] at fields
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨kind, x, y, -⟩ := fields
  rw [kind, x, y]
  cases den.constructor with
  | zero tag level => exact .zero tag level
  | param tag level => exact .param tag level
  | succ tag _ _ level => exact .succ tag level
  | max tag _ _ _ _ level => exact .max tag level
  | imax tag _ _ _ _ level => exact .imax tag level

/-- The level record that a selected member reads at `start`. -/
theorem Live.shape (h : Live params events m r)
    (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) {start : Nat}
    (mem : level m.selector start ∈ m.reads) :
    Shape (Levels.read traces) (cell r.cur start) (cell r.cur (start + 1))
      (cell r.cur (start + 2)) (cell r.cur (start + 3)) := by
  have sent := h.request (bus := 4) (message := (List.range' start 7).map c) mem
  simp only [List.map_map, Function.comp_def, total] at sent
  exact shape_of_record batch levels sent

/-- The level array record that a selected member reads at `start`. -/
theorem Live.view (h : Live params events m r)
    (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) {start : Nat}
    (mem : array m.selector start ∈ m.reads) :
    Arrays.View .level traces (cell r.cur start) (cell r.cur (start + 1))
      (cell r.cur (start + 2)) (cell r.cur (start + 3)) (cell r.cur (start + 4)) := by
  have sent : ((6, [cell r.cur start, cell r.cur (start + 1), cell r.cur (start + 2),
      cell r.cur (start + 3), cell r.cur (start + 4), cell r.cur (start + 5)]), (1 : F)) ∈
      events := h.request (bus := 6) (message := (List.range' start 6).map c) mem
  exact Arrays.view (b := .level) batch arrays sent

end Batch

namespace Shape

variable {read : F → Level} {id kind x y : F}

theorem max_of_tag (s : Shape read id kind x y) (tag : kind = 3) :
    read id = .max (read x) (read y) := by
  cases s with
  | max _ level => exact level
  | zero t _ | param t _ | succ t _ | imax t _ => exact absurd (t.symm.trans tag) (by decide)

theorem imax_of_tag (s : Shape read id kind x y) (tag : kind = 4) :
    read id = .imax (read x) (read y) := by
  cases s with
  | imax _ level => exact level
  | zero t _ | param t _ | succ t _ | max t _ => exact absurd (t.symm.trans tag) (by decide)

theorem zero_of_tag (s : Shape read id kind x y) (tag : kind = 0) : read id = .zero := by
  cases s with
  | zero _ level => exact level
  | param t _ | succ t _ | max t _ | imax t _ => exact absurd (t.symm.trans tag) (by decide)

theorem succ_of_tag (s : Shape read id kind x y) (tag : kind = 2) :
    read id = .succ (read x) := by
  cases s with
  | succ _ level => exact level
  | zero t _ | param t _ | max t _ | imax t _ => exact absurd (t.symm.trans tag) (by decide)

theorem param_of_tag (s : Shape read id kind x y) (tag : kind = 1) :
    read id = .param x.val := by
  cases s with
  | param _ level => exact level
  | zero t _ | succ t _ | max t _ | imax t _ => exact absurd (t.symm.trans tag) (by decide)

/-- The kind of a record whose level reads as `zero`. -/
theorem tag_of_zero (s : Shape read id kind x y) (level : read id = .zero) : kind = 0 := by
  cases s with
  | zero tag _ => exact tag
  | param _ eq | succ _ eq | max _ eq | imax _ eq => rw [eq] at level; cases level

/-- A record of another kind does not read as a successor. -/
theorem not_succ (s : Shape read id kind x y) (tag : kind ≠ 2) (u : Level) :
    read id ≠ .succ u := by
  intro level
  cases s with
  | succ t _ => exact tag t
  | zero _ eq | param _ eq | max _ eq | imax _ eq => rw [eq] at level; cases level

/-- A record of another kind does not read as a `max`. -/
theorem not_max (s : Shape read id kind x y) (tag : kind ≠ 3) (a b : Level) :
    read id ≠ .max a b := by
  intro level
  cases s with
  | max t _ => exact tag t
  | zero _ eq | param _ eq | succ _ eq | imax _ eq => rw [eq] at level; cases level

end Shape

#print axioms provider_of_request
#print axioms shape_of_record
#print axioms Live.shape
#print axioms Live.view

end VLean.K.LevelNorm
