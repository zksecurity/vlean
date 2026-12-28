import Proof.K.Nested.Header
import Proof.K.Nested.HeaderRest.Inventory

/-! One entry for each index of the header tables 4 to 13.

The argument is the one of `Header.Chain`. A token of a table is provided by
the header row at index zero, by the entry row of the previous index, or by
the parent entry at index zero, and each of these rows requests a token of
its own or is the header row. The position of an entry has two parent
indices here, and the depth of a table is at most three. -/

set_option autoImplicit false
namespace VLean.K.Nested.HeaderRest
open Swirl Expressions
open LevelNorm (Member need natural)
open Judgment.Normal (Active)
open Header (Site RowAt Emits hdr)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-! ## Rows -/

/-- Row `j` of the AIR of `m`, selected for `m`. -/
structure Row (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (m : Member) (j : Nat) (r : Frame) : Prop where
  place : ∃ a, RowAt key pvs traces m.air j a r
  active : Active params events m r

/-- Row `j` of this AIR with this selector set. -/
def Selected (key : OracleCircuit) (pvs : List (Array F)) (traces : List (Option Trace))
    (air sel j : Nat) (r : Frame) : Prop :=
  ∃ a, RowAt key pvs traces air j a r ∧ cell r.cur sel = 1

theorem base_check (checked : checkInventory key = true) : Header.checkInventory key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.1.1.1

theorem bus_check (checked : checkInventory key = true) {bus : Nat} {members : List Member}
    (listed : (bus, members) ∈ buses) : Judgment.Normal.checkBus key bus members = true := by
  simp only [checkInventory, Bool.and_eq_true, List.all_eq_true] at checked
  exact checked.1.1.2 _ listed

private theorem row_check (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows) {a : Air}
    (at_ : key.circuit.airs[m.air]? = some a) : Header.contains m a = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  simpa only [at_, Option.any_some] using List.all_eq_true.mp checked.1.2 m listed

private theorem chain_check (checked : checkInventory key = true) : checkChain key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.2

theorem chain_single (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) : Header.Single events 225 :=
  Header.chain_single batch (base_check checked)

/-- A selected row carries the listed polynomials, requests and bounds. -/
theorem row_of_selected (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows) {j : Nat} {r : Frame}
    (h : Selected key pvs traces m.air m.selector j r) : Row key params pvs traces events m j r := by
  obtain ⟨a, at_, live⟩ := h
  have content := row_check checked listed at_.1
  simp only [Header.contains, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at content
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := content
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact ⟨⟨a, at_⟩, live, fun mem => (row_total accepted).1 _ (zeros _ mem),
    fun mem => included _ (L.row_emit accepted (reads _ mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩

theorem selector_bit (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {m : Member} (listed : m ∈ rows) {j : Nat} {a : Air} {r : Frame}
    (at_ : RowAt key pvs traces m.air j a r) : cell r.cur m.selector = 0 ∨ cell r.cur m.selector = 1 := by
  have content := row_check checked listed at_.1
  simp only [Header.contains, Bool.and_eq_true] at content
  obtain ⟨out, accepted, _⟩ := at_.checked batch.evaluation
  exact Range.requestCountBit_sound content.1.1.1 (row_total accepted).1

theorem Row.selected {m : Member} {j : Nat} {r : Frame} (h : Row key params pvs traces events m j r) :
    Selected key pvs traces m.air m.selector j r := by
  obtain ⟨a, at_⟩ := h.place
  exact ⟨a, at_, h.active.live⟩

theorem Selected.row {air sel j : Nat} {r : Frame} (h : Selected key pvs traces air sel j r)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {m : Member} (listed : m ∈ rows) (same : m.air = air ∧ m.selector = sel) :
    Row key params pvs traces events m j r := by
  obtain ⟨rfl, rfl⟩ := same
  exact row_of_selected batch checked listed h

theorem Selected.frame_eq {air sel sel' j : Nat} {r r' : Frame} (h : Selected key pvs traces air sel j r)
    (h' : Selected key pvs traces air sel' j r') : r = r' := by
  obtain ⟨_, h, _⟩ := h
  obtain ⟨_, h', _⟩ := h'
  exact (h.unique h').2

/-- A row with the header selector is the header row of `Header`. -/
theorem Selected.header {j : Nat} {r : Frame} (h : Selected key pvs traces 242 0 j r)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true) :
    Header.Row key params pvs traces events hdr j r :=
  Header.Selected.row (sel := 0) h batch (base_check checked) (by simp [Header.rows]) rfl

theorem of_header {j : Nat} {r : Frame} (h : Header.Row key params pvs traces events hdr j r) :
    Selected key pvs traces 242 0 j r := h.selected

/-! ## Tokens -/

/-- The position of an entry in the ten tables. -/
structure Coord where
  block : F
  first : F
  tab : F
  p1 : F
  p2 : F
  index : F
  deriving DecidableEq

def Coord.message (x : Coord) (s1 s2 : F) : List F :=
  [x.block, x.first, x.tab, x.p1, x.p2, x.index, s1, s2]

/-- The site provides a token at this position with these running sums. -/
def Provided (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) (s1 s2 : F) (s : Site) : Prop :=
  Emits key params pvs traces s ((225, x.message s1 s2), -1)

def Taken (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) (s1 s2 : F) (s : Site) : Prop :=
  Emits key params pvs traces s ((225, x.message s1 s2), 1)

def Entry.coord (e : Entry) (params : Array F) (r : Frame) : Coord :=
  ⟨cell r.cur e.block, cell r.cur e.first, e.tab, total params r e.p1, total params r e.p2, cell r.cur e.index⟩

def Child.coord (t : Child) (params : Array F) (r : Frame) (i : F) : Coord :=
  ⟨cell r.cur t.entry.block, cell r.cur t.entry.first, t.tab, total params r t.p1, total params r t.p2, i⟩

private theorem source_listed : ∀ s ∈ sources, (s.air = 242 ∧ s.selector = 0) ∨
    ∃ m ∈ rows, m.air = s.air ∧ m.selector = s.selector := by decide

private theorem sink_listed : ∀ s ∈ sinks, ∃ m ∈ rows, m.air = s.air ∧ m.selector = s.selector := by decide

/-- A counted token of one of the ten tables comes from a listed register. -/
private theorem chain_event (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {s : Site} {msg : List F} {m tab : F}
    (h : Emits key params pvs traces s ((225, msg), m)) (nonzero : m ≠ 0)
    (at_ : msg[2]? = some tab) (listed : tab ∈ tabs) :
    ∃ r, (∃ t ∈ sources, m = -1 ∧ s = ⟨t.air, s.row, t.register⟩ ∧
        Selected key pvs traces t.air t.selector s.row r ∧ msg = t.message.map (total params r)) ∨
      (∃ t ∈ sinks, m = 1 ∧ s = ⟨t.air, s.row, t.register⟩ ∧
        Selected key pvs traces t.air t.selector s.row r ∧ msg = t.message.map (total params r)) := by
  have list := chain_check checked
  simp only [checkChain, Bool.and_eq_true] at list
  obtain ⟨a, r, it, place, id, mem, itAt, eq⟩ := h.origin batch
  have bus : it.bus = 225 := congrArg (fun e : Event => e.1.1) eq
  have msgEq : it.message.map (total params r) = msg := congrArg (fun e : Event => e.1.2) eq
  have count : total params r it.count = m := congrArg Prod.snd eq
  have own : otherTable it.message = false := by
    rw [← msgEq, List.getElem?_map] at at_
    unfold otherTable
    split
    · next t same =>
      rw [same] at at_
      have : t = tab := Option.some.inj at_
      rw [this]
      simpa using listed
    · rfl
  have route := List.all_eq_true.mp (List.all_eq_true.mp list.1.1 a mem) _ itAt
  simp only [bus, bne_self_eq_false, Bool.false_or, own, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, id] at route
  obtain ⟨air, j, n⟩ := s
  simp only at place route
  refine ⟨r, ?_⟩
  rcases route with ⟨t, among, ⟨rfl, rfl⟩, rfl⟩ | ⟨t, among, ⟨rfl, rfl⟩, rfl⟩
  · have bit : cell r.cur t.selector = 0 ∨ cell r.cur t.selector = 1 := by
      rcases source_listed t among with ⟨air, sel⟩ | ⟨row, rowMem, air, sel⟩
      · rw [air] at place
        rw [sel]
        exact Header.selector_bit batch (base_check checked) (m := hdr) (by simp [Header.rows]) place
      · exact sel ▸ selector_bit batch checked rowMem (air ▸ place)
    have count : -cell r.cur t.selector = m := count
    have live := bit.resolve_left fun z => nonzero (by rw [← count, z]; rfl)
    exact .inl ⟨t, among, by rw [← count, live], rfl, ⟨a, place, live⟩, msgEq.symm⟩
  · obtain ⟨row, rowMem, air, sel⟩ := sink_listed t among
    have count : cell r.cur t.selector = m := count
    have live := (sel ▸ selector_bit batch checked rowMem (air ▸ place)).resolve_left fun z => nonzero
      (count.symm.trans z)
    exact .inr ⟨t, among, count.symm.trans live, rfl, ⟨a, place, live⟩, msgEq.symm⟩

/-- The three kinds of rows that provide a token. -/
inductive Origin (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) (s1 s2 : F) (s : Site) : Prop where
  | root (t : Root) (r : Frame) (listed : t ∈ roots) (site : s = ⟨242, s.row, t.start⟩)
      (row : Selected key pvs traces 242 0 s.row r)
      (coord : x = ⟨cell r.cur 56, cell r.cur 80, t.tab, 0, 0, 0⟩) (zero : s1 = 0 ∧ s2 = 0)
  | next (e : Entry) (r : Frame) (listed : e ∈ entries) (site : s = ⟨e.air, s.row, e.give⟩)
      (row : Selected key pvs traces e.air e.selector s.row r)
      (coord : x = { e.coord params r with index := 1 + cell r.cur e.index })
      (sums : s1 = total params r e.b1 ∧ s2 = total params r e.b2)
  | child (t : Child) (r : Frame) (listed : t ∈ children) (site : s = ⟨t.entry.air, s.row, t.start⟩)
      (row : Selected key pvs traces t.entry.air t.entry.selector s.row r) (coord : x = t.coord params r 0)
      (zero : s1 = 0 ∧ s2 = 0)

/-- The three kinds of rows that request a token. -/
inductive Use (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) (s1 s2 : F) (s : Site) : Prop where
  | root (t : Root) (r : Frame) (listed : t ∈ roots) (site : s = ⟨242, s.row, t.stop⟩)
      (row : Selected key pvs traces 242 1 s.row r)
      (coord : x = ⟨cell r.cur 56, cell r.cur 63, t.tab, 0, 0, cell r.cur t.count⟩)
      (sums : s1 = total params r t.s1 ∧ s2 = total params r t.s2)
  | take (e : Entry) (r : Frame) (listed : e ∈ entries) (site : s = ⟨e.air, s.row, e.take⟩)
      (row : Selected key pvs traces e.air e.selector s.row r) (coord : x = e.coord params r)
      (sums : s1 = total params r e.a1 ∧ s2 = total params r e.a2)
  | child (t : Child) (r : Frame) (listed : t ∈ children) (site : s = ⟨t.entry.air, s.row, t.stop⟩)
      (row : Selected key pvs traces t.entry.air t.entry.selector s.row r)
      (coord : x = t.coord params r (total params r t.count)) (zero : s1 = 0 ∧ s2 = 0)

private theorem coord_eq {x y : Coord} {a b a' b' : F} (h : x.message a b = y.message a' b') :
    x = y ∧ a = a' ∧ b = b' := by
  obtain ⟨_, _, _, _, _, _⟩ := x
  obtain ⟨_, _, _, _, _, _⟩ := y
  simp only [Coord.message, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

theorem Provided.origin {x : Coord} {s1 s2 : F} {s : Site}
    (h : Provided key params pvs traces x s1 s2 s)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (listed : x.tab ∈ tabs) : Origin key params pvs traces x s1 s2 s := by
  obtain ⟨r, ⟨t, among, _, site, row, msg⟩ | ⟨_, _, one, _⟩⟩ :=
    chain_event batch checked h (by decide) rfl listed
  · simp only [sources, List.mem_append, List.mem_map] at among
    rcases among with (⟨t, among, rfl⟩ | ⟨e, among, rfl⟩) | ⟨t, among, rfl⟩
    · obtain ⟨coord, zero⟩ := coord_eq (y := ⟨cell r.cur 56, cell r.cur 80, t.tab, 0, 0, 0⟩)
        (a' := 0) (b' := 0) msg
      exact .root t r among site row coord zero
    · obtain ⟨coord, sums⟩ := coord_eq (y := { e.coord params r with index := 1 + cell r.cur e.index })
        (a' := total params r e.b1) (b' := total params r e.b2) msg
      exact .next e r among site row coord sums
    · obtain ⟨coord, zero⟩ := coord_eq (y := t.coord params r 0) (a' := 0) (b' := 0) msg
      exact .child t r among site row coord zero
  · exact absurd one (by decide)

theorem Taken.use {x : Coord} {s1 s2 : F} {s : Site} (h : Taken key params pvs traces x s1 s2 s)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (listed : x.tab ∈ tabs) : Use key params pvs traces x s1 s2 s := by
  obtain ⟨r, ⟨_, _, one, _⟩ | ⟨t, among, _, site, row, msg⟩⟩ :=
    chain_event batch checked h (by decide) rfl listed
  · exact absurd one (by decide)
  · simp only [sinks, List.mem_append, List.mem_map] at among
    rcases among with (⟨t, among, rfl⟩ | ⟨e, among, rfl⟩) | ⟨t, among, rfl⟩
    · obtain ⟨coord, sums⟩ := coord_eq (y := ⟨cell r.cur 56, cell r.cur 63, t.tab, 0, 0, cell r.cur t.count⟩)
        (a' := total params r t.s1) (b' := total params r t.s2) msg
      exact .root t r among site row coord sums
    · obtain ⟨coord, sums⟩ := coord_eq (y := e.coord params r)
        (a' := total params r e.a1) (b' := total params r e.a2) msg
      exact .take e r among site row coord sums
    · obtain ⟨coord, zero⟩ := coord_eq (y := t.coord params r (total params r t.count)) (a' := 0) (b' := 0) msg
      exact .child t r among site row coord zero

private theorem Selected.gives {j : Nat} {r : Frame} {t : Source}
    (h : Selected key pvs traces t.air t.selector j r)
    (checked : checkInventory key = true) (listed : t ∈ sources) :
    Emits key params pvs traces ⟨t.air, j, t.register⟩ ((225, t.message.map (total params r)), -1) := by
  obtain ⟨a, at_, live⟩ := h
  have list := chain_check checked
  simp only [checkChain, Bool.and_eq_true, List.all_eq_true] at list
  have here := list.1.2 t listed
  rw [at_.1, Option.any_some, decide_eq_true_eq] at here
  exact ⟨a, r, t.interaction, at_, here, by simp only [emit, Source.interaction, total, live]⟩

private theorem Selected.takes {j : Nat} {r : Frame} {t : Sink}
    (h : Selected key pvs traces t.air t.selector j r)
    (checked : checkInventory key = true) (listed : t ∈ sinks) :
    Emits key params pvs traces ⟨t.air, j, t.register⟩ ((225, t.message.map (total params r)), 1) := by
  obtain ⟨a, at_, live⟩ := h
  have list := chain_check checked
  simp only [checkChain, Bool.and_eq_true, List.all_eq_true] at list
  have here := list.2 t listed
  rw [at_.1, Option.any_some, decide_eq_true_eq] at here
  exact ⟨a, r, t.interaction, at_, here, by simp only [emit, Sink.interaction, total, live]⟩

theorem entry_takes (checked : checkInventory key = true) {e : Entry} (listed : e ∈ entries)
    {j : Nat} {r : Frame} (h : Selected key pvs traces e.air e.selector j r) :
    Taken key params pvs traces (e.coord params r) (total params r e.a1) (total params r e.a2) ⟨e.air, j, e.take⟩ :=
  Selected.takes (t := .take e) h checked (by simp [sinks, listed])

theorem entry_gives (checked : checkInventory key = true) {e : Entry} (listed : e ∈ entries)
    {j : Nat} {r : Frame} (h : Selected key pvs traces e.air e.selector j r) :
    Provided key params pvs traces { e.coord params r with index := 1 + cell r.cur e.index }
      (total params r e.b1) (total params r e.b2) ⟨e.air, j, e.give⟩ :=
  Selected.gives (t := .next e) h checked (by simp [sources, listed])

theorem child_takes (checked : checkInventory key = true) {t : Child} (listed : t ∈ children)
    {j : Nat} {r : Frame} (h : Selected key pvs traces t.entry.air t.entry.selector j r) :
    Taken key params pvs traces (t.coord params r (total params r t.count)) 0 0 ⟨t.entry.air, j, t.stop⟩ :=
  Selected.takes (t := .child t) h checked (by simp [sinks, listed])

theorem root_takes (checked : checkInventory key = true) {t : Root} (listed : t ∈ roots)
    {j : Nat} {r : Frame} (h : Selected key pvs traces 242 1 j r) :
    Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 63, t.tab, 0, 0, cell r.cur t.count⟩
      (total params r t.s1) (total params r t.s2) ⟨242, j, t.stop⟩ :=
  Selected.takes (t := .root t) h checked (by simp [sinks, listed])

theorem root_gives (checked : checkInventory key = true) {t : Root} (listed : t ∈ roots)
    {j : Nat} {r : Frame} (h : Selected key pvs traces 242 0 j r) :
    Provided key params pvs traces ⟨cell r.cur 56, cell r.cur 80, t.tab, 0, 0, 0⟩ 0 0 ⟨242, j, t.start⟩ :=
  Selected.gives (t := .root t) h checked (by simp [sources, listed])

/-- The index of an entry is a checked natural. -/
theorem index_bound (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {e : Entry} (listed : e ∈ entries) {j : Nat} {r : Frame}
    (h : Selected key pvs traces e.air e.selector j r) : (cell r.cur e.index).val < 2 ^ 28 := by
  have found : ∀ e ∈ entries, ∃ m ∈ rows, (m.air = e.air ∧ m.selector = e.selector) ∧
      natural m.selector e.index ∈ m.splits := by decide
  obtain ⟨m, mem, same, split⟩ := found e listed
  exact (h.row batch checked mem same).active.natBound split

private theorem add_left_inj {i j : F} (h : 1 + i = 1 + j) : i = j := by grind

/-- The position of the row before a provided token. -/
private theorem before {e : Entry} {r : Frame} {b f tab p1 p2 i : F}
    (coord : (⟨b, f, tab, p1, p2, i⟩ : Coord) = { e.coord params r with index := 1 + cell r.cur e.index }) :
    e.coord params r = ⟨b, f, tab, p1, p2, cell r.cur e.index⟩ := by
  simp only [Entry.coord, Coord.mk.injEq] at coord ⊢
  exact ⟨coord.1.symm, coord.2.1.symm, coord.2.2.1.symm, coord.2.2.2.1.symm, coord.2.2.2.2.1.symm, trivial⟩

/-! ## Uniqueness -/

/-- One site at most provides a token at this position. -/
def Once (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) : Prop :=
  ∀ ⦃s s' : Site⦄ ⦃a b a' b' : F⦄, Provided key params pvs traces x a b s →
    Provided key params pvs traces x a' b' s' → s = s'

/-- With one provider at a position there is one request there. -/
theorem Once.taken {x : Coord} (once : Once key params pvs traces x)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {s s' : Site} {a b a' b' : F} (h : Taken key params pvs traces x a b s)
    (h' : Taken key params pvs traces x a' b' s') : s = s' ∧ a = a' ∧ b = b' := by
  have single := chain_single batch checked
  obtain ⟨p, give⟩ := Header.provided_of_requested batch single (by decide) h
  obtain ⟨p', give'⟩ := Header.provided_of_requested batch single (by decide) h'
  cases once give give'
  obtain ⟨-, rfl, rfl⟩ := coord_eq (congrArg (fun e : Event => e.1.2) (Header.Emits.event_eq give give'))
  exact ⟨Header.request_unique batch single (by decide) (fun _ _ g g' => once g g') h h', rfl, rfl⟩

private theorem entry_of_take : ∀ e ∈ entries, ∀ e' ∈ entries, e.air = e'.air → e.take = e'.take → e = e' := by
  decide

/-- Uniqueness at index zero extends to every index of the table. -/
private theorem once_of_start (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p1 p2 : F} (listed : tab ∈ tabs)
    (start : Once key params pvs traces ⟨b, f, tab, p1, p2, 0⟩) (i : F) :
    Once key params pvs traces ⟨b, f, tab, p1, p2, i⟩ := by
  induction n : i.val generalizing i with
  | zero =>
    have : i = 0 := Fin.ext n
    exact this ▸ start
  | succ n ih =>
    intro s s' a1 a2 a1' a2' h h'
    have nonzero : i ≠ 0 := by rintro rfl; exact absurd n (by simp)
    cases h.origin batch checked listed with
    | root t r _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | child t r _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | next e r mem site row coord _ =>
      cases h'.origin batch checked listed with
      | root t r _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
      | child t r _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
      | next e' r' mem' site' row' coord' _ =>
        have bound := index_bound batch checked mem row
        have here : i = 1 + cell r.cur e.index := congrArg Coord.index coord
        have there : i = 1 + cell r'.cur e'.index := congrArg Coord.index coord'
        have same := before coord
        have same' := before coord'
        rw [← add_left_inj (here.symm.trans there)] at same'
        have older := ih (cell r.cur e.index) (by
          have := Header.succ_val bound
          rw [← here] at this
          omega)
        have both := (older.taken batch checked (same ▸ entry_takes checked mem row)
          (same' ▸ entry_takes checked mem' row')).1
        have eq := entry_of_take e mem e' mem' (congrArg Site.air both) (congrArg Site.register both)
        subst eq
        rw [site, site', (Site.mk.inj both).2.1]

private theorem start_cases {x : Coord} (zero : x.index = 0) {s1 s2 : F} {s : Site}
    (h : Provided key params pvs traces x s1 s2 s)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (listed : x.tab ∈ tabs) :
    (∃ t ∈ roots, ∃ r, s = ⟨242, s.row, t.start⟩ ∧ Selected key pvs traces 242 0 s.row r ∧
      x = ⟨cell r.cur 56, cell r.cur 80, t.tab, 0, 0, 0⟩) ∨
    (∃ t ∈ children, ∃ r, s = ⟨t.entry.air, s.row, t.start⟩ ∧
      Selected key pvs traces t.entry.air t.entry.selector s.row r ∧ x = t.coord params r 0) := by
  cases h.origin batch checked listed with
  | root t r mem site row coord _ => exact .inl ⟨t, mem, r, site, row, coord⟩
  | child t r mem site row coord _ => exact .inr ⟨t, mem, r, site, row, coord⟩
  | next e r mem site row coord _ =>
    have bound := index_bound batch checked mem row
    have here : x.index = 1 + cell r.cur e.index := congrArg Coord.index coord
    have := Header.succ_val bound
    rw [← here, zero] at this
    exact absurd this (by simp)

/-- The tables that the header row starts, and those that an entry row starts. -/
def tops : List F := [4, 6, 10, 11]
def nesteds : List F := [5, 7, 8, 9, 12, 13]

theorem tops_listed : ∀ tab ∈ tops, tab ∈ tabs := by simp [tops, tabs]
theorem nesteds_listed : ∀ tab ∈ nesteds, tab ∈ tabs := by simp [nesteds, tabs]
private theorem tabs_cases : ∀ tab ∈ tabs, tab ∈ tops ∨ tab ∈ nesteds := by
  simp [tabs, tops, nesteds]
private theorem root_tab : ∀ t ∈ roots, t.tab ∈ tops := by decide
private theorem child_tab : ∀ t ∈ children, t.tab ∈ nesteds := by decide
private theorem apart : ∀ tab ∈ tops, tab ∉ nesteds := by
  simp [tops, nesteds]

/-- A top-level table has one entry at each index. -/
private theorem once_root (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p1 p2 : F} (top : tab ∈ tops) (i : F) :
    Once key params pvs traces ⟨b, f, tab, p1, p2, i⟩ := by
  have listed := tops_listed tab top
  have noChild : ∀ t ∈ children, tab ≠ t.tab := fun t mem eq => apart tab top (eq ▸ child_tab t mem)
  refine once_of_start batch checked listed ?_ i
  intro s s' a1 a2 a1' a2' h h'
  rcases start_cases rfl h batch checked listed with ⟨t, mem, r, site, row, coord⟩ | ⟨t, mem, r, _, _, coord⟩
  · rcases start_cases rfl h' batch checked listed with ⟨t', mem', r', site', row', coord'⟩ | ⟨t, mem, r, _, _, coord⟩
    · simp only [Coord.mk.injEq] at coord coord'
      have eq : t = t' := (by decide : ∀ t ∈ roots, ∀ t' ∈ roots, t.tab = t'.tab → t = t') t mem t' mem'
        (coord.2.2.1.symm.trans coord'.2.2.1)
      subst eq
      rw [site, site', Header.hdr_unique batch (base_check checked) (row.header batch checked)
        (row'.header batch checked) (coord.2.1.symm.trans coord'.2.1)]
    · exact absurd (congrArg Coord.tab coord) (noChild t mem)
  · exact absurd (congrArg Coord.tab coord) (noChild t mem)

/-- The position of the parent entry of a nested table. -/
def Child.above (t : Child) (x : Coord) : Coord :=
  if t.deep then ⟨x.block, x.first, t.entry.tab, x.p1, 0, x.p2⟩ else ⟨x.block, x.first, t.entry.tab, 0, 0, x.p1⟩

private theorem parent_coord : ∀ t ∈ children, t.entry.p2 = k 0 ∧ (t.deep = false → t.entry.p1 = k 0) := by decide

private theorem coord_above {t : Child} (mem : t ∈ children) {r : Frame} {i : F} :
    t.entry.coord params r = t.above (t.coord params r i) := by
  have facts := parent_coord t mem
  cases deep : t.deep with
  | true => simp only [Child.above, Child.coord, Child.p1, Child.p2, Entry.coord, deep, ite_true, facts.1, total]
  | false =>
    simp only [Child.above, Child.coord, Child.p1, Child.p2, Entry.coord, deep, Bool.false_eq_true, ite_false,
      facts.1, facts.2 deep, total]

/-- A nested table has one entry at each index if its parent table does. -/
private theorem once_child (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p1 p2 : F} (nested : tab ∈ nesteds)
    (parent : ∀ t ∈ children, t.tab = tab → ∀ q1 q2 i, Once key params pvs traces ⟨b, f, t.entry.tab, q1, q2, i⟩)
    (i : F) : Once key params pvs traces ⟨b, f, tab, p1, p2, i⟩ := by
  have listed := nesteds_listed tab nested
  have noRoot : ∀ t ∈ roots, tab ≠ t.tab := fun t mem eq => apart t.tab (root_tab t mem) (eq ▸ nested)
  refine once_of_start batch checked listed ?_ i
  intro s s' a1 a2 a1' a2' h h'
  rcases start_cases rfl h batch checked listed with ⟨t, mem, r, _, _, coord⟩ | ⟨t, mem, r, site, row, coord⟩
  · exact absurd (congrArg Coord.tab coord) (noRoot t mem)
  rcases start_cases rfl h' batch checked listed with ⟨t, mem, r, _, _, coord⟩ | ⟨t', mem', r', site', row', coord'⟩
  · exact absurd (congrArg Coord.tab coord) (noRoot t mem)
  have tabEq : t.tab = tab := (congrArg Coord.tab coord).symm
  have tabEq' : t'.tab = tab := (congrArg Coord.tab coord').symm
  have alike := (by decide : ∀ t ∈ children, ∀ t' ∈ children, t.tab = t'.tab →
    t.entry.tab = t'.entry.tab ∧ t.deep = t'.deep) t mem t' mem' (tabEq.trans tabEq'.symm)
  have up := coord_above (params := params) mem (r := r) (i := 0)
  have up' := coord_above (params := params) mem' (r := r') (i := 0)
  rw [← coord] at up
  rw [← coord', show t'.above = t.above by funext x; simp only [Child.above, alike]] at up'
  have once : Once key params pvs traces (t.above ⟨b, f, tab, p1, p2, 0⟩) := by
    unfold Child.above
    split <;> exact parent t mem tabEq _ _ _
  have member := (by decide : ∀ t ∈ children, t.entry ∈ entries)
  have both := (once.taken batch checked (up ▸ entry_takes checked (member t mem) row)
    (up' ▸ entry_takes checked (member t' mem') row')).1
  have entry := entry_of_take _ (member t mem) _ (member t' mem') (congrArg Site.air both)
    (congrArg Site.register both)
  have eq : t = t' := (by decide : ∀ t ∈ children, ∀ t' ∈ children, t.entry = t'.entry → t.tab = t'.tab → t = t')
    t mem t' mem' entry (tabEq.trans tabEq'.symm)
  subst eq
  rw [site, site', (Site.mk.inj both).2.1]

/-- One register at most provides a token at each position of the ten tables. -/
theorem provided_once (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (listed : x.tab ∈ tabs) :
    Once key params pvs traces x := by
  have shallow : ∀ {b f tab p1 p2 i : F}, tab ∈ nesteds → tab ≠ 9 →
      Once key params pvs traces ⟨b, f, tab, p1, p2, i⟩ := fun {b f tab p1 p2 i} nested other =>
    once_child batch checked nested (fun t mem eq q1 q2 i => once_root batch checked
      ((by decide : ∀ t ∈ children, t.tab ≠ 9 → t.entry.tab ∈ tops) t mem (eq ▸ other)) i) i
  rcases tabs_cases x.tab listed with top | nested
  · exact once_root batch checked top x.index
  · by_cases deep : x.tab = 9
    · refine once_child batch checked nested (fun t mem eq q1 q2 i => ?_) x.index
      have := (by decide : ∀ t ∈ children, t.tab = 9 → t.entry.tab ∈ nesteds ∧ t.entry.tab ≠ 9) t mem (eq.trans deep)
      exact shallow this.1 this.2
    · exact shallow nested deep

/-- One register at most requests a token at each position, and the running
sums at a position are determined. -/
theorem taken_once (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (listed : x.tab ∈ tabs) {s s' : Site} {a b a' b' : F}
    (h : Taken key params pvs traces x a b s) (h' : Taken key params pvs traces x a' b' s') :
    s = s' ∧ a = a' ∧ b = b' :=
  (provided_once batch checked listed).taken batch checked h h'

/-- Two entry rows at the same position are the same row and the same rule. -/
theorem entry_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {e e' : Entry} (mem : e ∈ entries) (mem' : e' ∈ entries)
    {j j' : Nat} {r r' : Frame} (h : Selected key pvs traces e.air e.selector j r)
    (h' : Selected key pvs traces e'.air e'.selector j' r') (same : e.coord params r = e'.coord params r') :
    e = e' ∧ j = j' ∧ r = r' := by
  have listed : e.tab ∈ tabs := (by decide : ∀ e ∈ entries, e.tab ∈ tabs) e mem
  have both := (taken_once batch checked (x := e.coord params r) listed (entry_takes checked mem h)
    (same ▸ entry_takes checked mem' h')).1
  have row : j = j' := congrArg Site.row both
  subst row
  have eq := entry_of_take e mem e' mem' (congrArg Site.air both) (congrArg Site.register both)
  subst eq
  exact ⟨rfl, rfl, h.frame_eq h'⟩

/-! ## Coverage -/

/-- An entry row at a position. -/
def EntryAt (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) : Prop :=
  ∃ e ∈ entries, ∃ j r, Selected key pvs traces e.air e.selector j r ∧ e.coord params r = x

/-- Below a requested token every index has an entry. -/
theorem entry_below (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p1 p2 i : F} (listed : tab ∈ tabs) {s : Site} {s1 s2 : F}
    (h : Taken key params pvs traces ⟨b, f, tab, p1, p2, i⟩ s1 s2 s) {n : F} (lt : n.val < i.val) :
    EntryAt key params pvs traces ⟨b, f, tab, p1, p2, n⟩ := by
  induction m : i.val generalizing i s s1 s2 with
  | zero => omega
  | succ m ih =>
    obtain ⟨s', give⟩ := Header.provided_of_requested batch (chain_single batch checked) (by decide) h
    have nonzero : i ≠ 0 := by rintro rfl; exact absurd m (by simp)
    cases Provided.origin give batch checked listed with
    | root t r _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | child t r _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | next e r mem _ row coord _ =>
      have here : i = 1 + cell r.cur e.index := congrArg Coord.index coord
      have val := Header.succ_val (index_bound batch checked mem row)
      rw [← here] at val
      have same := before coord
      by_cases last : n = cell r.cur e.index
      · exact ⟨e, mem, _, r, row, last ▸ same⟩
      · have : n.val ≠ (cell r.cur e.index).val := fun eq => last (Fin.ext eq)
        exact ih (same ▸ entry_takes checked mem row) (by omega) (by omega)

/-- The site closes a table: it is not the request of an entry row. -/
def Closes (s : Site) : Prop := ∀ e ∈ entries, ¬(s.air = e.air ∧ s.register = e.take)

/-- A closed table has no entry at or above its count. -/
theorem entry_lt (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p1 p2 i n : F} (listed : tab ∈ tabs) {s : Site} {s1 s2 : F}
    (stop : Taken key params pvs traces ⟨b, f, tab, p1, p2, n⟩ s1 s2 s) (closes : Closes s)
    (entry : EntryAt key params pvs traces ⟨b, f, tab, p1, p2, i⟩) : i.val < n.val := by
  by_contra ge
  have at_ : EntryAt key params pvs traces ⟨b, f, tab, p1, p2, n⟩ := by
    by_cases same : n = i
    · exact same ▸ entry
    · obtain ⟨e, mem, j, r, row, coord⟩ := entry
      have : n.val ≠ i.val := fun eq => same (Fin.ext eq)
      exact entry_below batch checked listed (coord ▸ entry_takes checked mem row) (by omega)
  obtain ⟨e, mem, j, r, row, coord⟩ := at_
  have both := (taken_once batch checked listed stop (coord ▸ entry_takes checked mem row)).1
  exact closes e mem ⟨congrArg Site.air both, congrArg Site.register both⟩

/-- A table has an entry exactly at the indices below the index of its
closing request. -/
theorem entry_iff (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p1 p2 n : F} (listed : tab ∈ tabs) {s : Site} {s1 s2 : F}
    (stop : Taken key params pvs traces ⟨b, f, tab, p1, p2, n⟩ s1 s2 s) (closes : Closes s) (i : F) :
    EntryAt key params pvs traces ⟨b, f, tab, p1, p2, i⟩ ↔ i.val < n.val :=
  ⟨entry_lt batch checked listed stop closes, entry_below batch checked listed stop⟩

/-- One request at most closes a table. -/
theorem stop_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p1 p2 i i' : F} (listed : tab ∈ tabs) {s s' : Site}
    {s1 s2 s1' s2' : F}
    (h : Taken key params pvs traces ⟨b, f, tab, p1, p2, i⟩ s1 s2 s) (closes : Closes s)
    (h' : Taken key params pvs traces ⟨b, f, tab, p1, p2, i'⟩ s1' s2' s') (closes' : Closes s') :
    i = i' ∧ s = s' := by
  have same : i = i' := by
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val i'.val with lt | eq | lt
    · exact absurd (entry_lt batch checked listed h closes (entry_below batch checked listed h' lt)) (by omega)
    · exact eq
    · exact absurd (entry_lt batch checked listed h' closes' (entry_below batch checked listed h lt)) (by omega)
  subst same
  exact ⟨rfl, (taken_once batch checked listed h h').1⟩

/-- An entry at some index shows that its table was started. -/
private theorem started (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p1 p2 i : F} (listed : tab ∈ tabs)
    (entry : EntryAt key params pvs traces ⟨b, f, tab, p1, p2, i⟩) :
    ∃ s1 s2 s, Provided key params pvs traces ⟨b, f, tab, p1, p2, 0⟩ s1 s2 s := by
  have first : EntryAt key params pvs traces ⟨b, f, tab, p1, p2, 0⟩ := by
    by_cases zero : i = 0
    · exact zero ▸ entry
    · obtain ⟨e, mem, j, r, row, coord⟩ := entry
      refine entry_below batch checked listed (coord ▸ entry_takes checked mem row) ?_
      have : i.val ≠ 0 := fun eq => zero (Fin.ext eq)
      change 0 < i.val
      omega
  obtain ⟨e, mem, j, r, row, coord⟩ := first
  exact ⟨_, _, Header.provided_of_requested batch (chain_single batch checked) (by decide)
    (coord ▸ entry_takes checked mem row)⟩

private theorem child_closes : ∀ t ∈ children, ∀ j, Closes ⟨t.entry.air, j, t.stop⟩ := fun t mem _ =>
  (by decide : ∀ t ∈ children, ∀ e ∈ entries, ¬(t.entry.air = e.air ∧ t.stop = e.take)) t mem

/-- An entry of a nested table lies below its parent entry, and its index is
below the count stated there. -/
theorem parent_of_entry (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (nested : x.tab ∈ nesteds)
    (entry : EntryAt key params pvs traces x) :
    ∃ t ∈ children, ∃ j r, Selected key pvs traces t.entry.air t.entry.selector j r ∧
      t.coord params r x.index = x ∧ x.index.val < (total params r t.count).val := by
  have listed := nesteds_listed _ nested
  obtain ⟨s1, s2, s, start⟩ := started batch checked listed entry
  rcases start_cases rfl start batch checked listed with ⟨t, mem, r, _, _, coord⟩ | ⟨t, mem, r, _, row, coord⟩
  · have eq : x.tab = t.tab := congrArg Coord.tab coord
    exact absurd (eq ▸ nested) (apart t.tab (root_tab t mem))
  · have same : ∀ i, t.coord params r i = ⟨x.block, x.first, x.tab, x.p1, x.p2, i⟩ := by
      intro i
      simp only [Child.coord, Coord.mk.injEq] at coord ⊢
      exact ⟨coord.1.symm, coord.2.1.symm, coord.2.2.1.symm, coord.2.2.2.1.symm, coord.2.2.2.2.1.symm, trivial⟩
    refine ⟨t, mem, _, r, row, same _, ?_⟩
    exact entry_lt batch checked listed (same _ ▸ child_takes checked mem row)
      (child_closes t mem _) entry

/-- A nested table has the size stated by its parent entry. -/
theorem child_entries (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {t : Child} (listed : t ∈ children) {j : Nat} {r : Frame}
    (h : Selected key pvs traces t.entry.air t.entry.selector j r) (i : F) :
    EntryAt key params pvs traces (t.coord params r i) ↔ i.val < (total params r t.count).val :=
  entry_iff batch checked (nesteds_listed _ (child_tab t listed)) (child_takes checked listed h)
    (child_closes t listed _) i

/-- An entry of a top-level table belongs to a header row. -/
theorem header_of_entry (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (top : x.tab ∈ tops)
    (entry : EntryAt key params pvs traces x) :
    ∃ j r, Header.Row key params pvs traces events hdr j r ∧ cell r.cur 56 = x.block ∧ cell r.cur 80 = x.first ∧
      x.p1 = 0 ∧ x.p2 = 0 := by
  have listed := tops_listed _ top
  obtain ⟨s1, s2, s, start⟩ := started batch checked listed entry
  rcases start_cases rfl start batch checked listed with ⟨t, mem, r, _, row, coord⟩ | ⟨t, mem, r, _, _, coord⟩
  · simp only [Coord.mk.injEq] at coord
    exact ⟨_, r, row.header batch checked, coord.1.symm, coord.2.1.symm, coord.2.2.2.1, coord.2.2.2.2.1⟩
  · have eq : x.tab = t.tab := congrArg Coord.tab coord
    exact absurd (eq ▸ child_tab t mem) (apart _ top)

/-! ## The close row -/

/-- Every header row has its close row, with the counts of the header. -/
theorem close_of_header (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Header.Row key params pvs traces events hdr j r) :
    ∃ j' r', Selected key pvs traces 242 1 j' r' ∧ cell r'.cur 56 = cell r.cur 56 ∧
      cell r'.cur 63 = cell r.cur 80 ∧ cell r'.cur 93 = cell r.cur 130 ∧ cell r'.cur 78 = cell r.cur 115 ∧
      cell r'.cur 81 = cell r.cur 118 ∧ cell r'.cur 96 = cell r.cur 133 ∧ cell r'.cur 75 = cell r.cur 112 := by
  obtain ⟨j', r', row, block, first, _⟩ := Header.close_of_header batch (base_check checked) h
  have sent := row.active.request (bus := 222)
    (message := [c 56, c 63, c 102, c 99, c 84, c 72, c 69, c 87, c 75, c 93, c 78, c 81, c 90, c 96, c 105,
      c 111, c 66, c 108]) (by decide)
  have read := Header.header_read batch (base_check checked) h sent first
  simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
  obtain ⟨_, _, _, _, _, _, _, _, naux, nslots, ncls, nminors, _, ntbls, _⟩ := read
  exact ⟨j', r', row.selected, block, first, nslots, ncls, nminors, ntbls, naux⟩

/-- The close requests of a top-level table, at the columns of the header. -/
theorem root_stops (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Header.Row key params pvs traces events hdr j r) :
    ∃ j', Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 4, 0, 0, cell r.cur 130⟩
        (cell r.cur 115) (cell r.cur 118) ⟨242, j', 109⟩ ∧
      Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 6, 0, 0, cell r.cur 115⟩
        (cell r.cur 118) 0 ⟨242, j', 110⟩ ∧
      Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 11, 0, 0, cell r.cur 133⟩ 0 0 ⟨242, j', 111⟩ ∧
      Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 10, 0, 0, cell r.cur 112⟩ 0 0 ⟨242, j', 112⟩ := by
  obtain ⟨j', r', row, block, first, nslots, ncls, nminors, ntbls, naux⟩ := close_of_header batch checked h
  have s := root_takes (params := params) checked (t := slots) (by simp [roots]) row
  have cl := root_takes (params := params) checked (t := classes) (by simp [roots]) row
  have t := root_takes (params := params) checked (t := tables) (by simp [roots]) row
  have a := root_takes (params := params) checked (t := auxs) (by simp [roots]) row
  simp only [slots, classes, tables, auxs, block, first, nslots, ncls, nminors, ntbls, naux, total] at s cl t a
  exact ⟨j', s, cl, t, a⟩

/-- The top-level tables have the sizes of the header. -/
theorem root_entries (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Header.Row key params pvs traces events hdr j r) (i : F) :
    (EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 4, 0, 0, i⟩ ↔ i.val < (cell r.cur 130).val) ∧
    (EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 6, 0, 0, i⟩ ↔ i.val < (cell r.cur 115).val) ∧
    (EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 11, 0, 0, i⟩ ↔ i.val < (cell r.cur 133).val) ∧
    (EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 10, 0, 0, i⟩ ↔ i.val < (cell r.cur 112).val) := by
  obtain ⟨j', s, cl, t, a⟩ := root_stops batch checked h
  have closes : ∀ t ∈ roots, ∀ e ∈ entries, ¬(242 = e.air ∧ t.stop = e.take) := by decide
  exact ⟨entry_iff batch checked (by simp [tabs]) s (closes slots (by simp [roots])) i,
    entry_iff batch checked (by simp [tabs]) cl (closes classes (by simp [roots])) i,
    entry_iff batch checked (by simp [tabs]) t (closes tables (by simp [roots])) i,
    entry_iff batch checked (by simp [tabs]) a (closes auxs (by simp [roots])) i⟩

end VLean.K.Nested.HeaderRest
