import Proof.K.Nested.Header.Anchor

/-! One table entry for each index.

A token is provided by the header row at index zero, by the entry row of the
previous index, or by the parent entry at index zero. Each of these rows
requests a token of its own or is the header row. So by induction on the
index, and on the depth of the table, one register at most provides a token
at a given index, and by the balance of the bus one register at most
requests it. The induction does not mention the running sum: two tokens at
the same index are the same token. -/

set_option autoImplicit false
namespace VLean.K.Nested.Header
open Swirl Expressions
open LevelNorm (Member need natural)
open Judgment.Normal (Active)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- The position of an entry in the four tables. -/
structure Coord where
  block : F
  first : F
  tab : F
  parent : F
  index : F
  deriving DecidableEq

def Coord.message (x : Coord) (sum : F) : List F :=
  [x.block, x.first, x.tab, x.parent, 0, x.index, sum, 0]

/-- The site provides a token at this position with this running sum. -/
def Provided (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) (sum : F) (s : Site) : Prop :=
  Emits key params pvs traces s ((225, x.message sum), -1)

def Taken (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) (sum : F) (s : Site) : Prop :=
  Emits key params pvs traces s ((225, x.message sum), 1)

/-- Row `j` of AIR 242 with this selector set. -/
def Selected (key : OracleCircuit) (pvs : List (Array F)) (traces : List (Option Trace))
    (sel j : Nat) (r : Frame) : Prop :=
  ∃ a, RowAt key pvs traces 242 j a r ∧ cell r.cur sel = 1

theorem Row.selected {m : Member} {j : Nat} {r : Frame}
    (h : Row key params pvs traces events m j r) : Selected key pvs traces m.selector j r := by
  obtain ⟨a, at_⟩ := h.place
  exact ⟨a, at_, h.active.live⟩

theorem Selected.row {sel j : Nat} {r : Frame} (h : Selected key pvs traces sel j r)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {m : Member} (listed : m ∈ rows) (same : m.selector = sel) :
    Row key params pvs traces events m j r := by
  obtain ⟨a, at_, live⟩ := h
  exact row_of_selected batch checked listed at_ (same ▸ live)

theorem Selected.frame_eq {sel sel' j : Nat} {r r' : Frame} (h : Selected key pvs traces sel j r)
    (h' : Selected key pvs traces sel' j r') : r = r' := by
  obtain ⟨_, h, _⟩ := h
  obtain ⟨_, h', _⟩ := h'
  exact (h.unique h').2

def Entry.coord (e : Entry) (params : Array F) (r : Frame) : Coord :=
  ⟨cell r.cur e.block, cell r.cur e.first, e.tab, Swirl.total params r e.parent, cell r.cur e.index⟩

def Child.coord (t : Child) (r : Frame) (i : F) : Coord :=
  ⟨cell r.cur t.entry.block, cell r.cur t.entry.first, t.tab, cell r.cur t.entry.index, i⟩

private theorem chain_check (checked : checkInventory key = true) : checkChain key = true := by
  simp only [checkInventory, Bool.and_eq_true] at checked
  exact checked.1.1.1.2

theorem chain_single (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) : Single events 225 := by
  have list := chain_check checked
  simp only [checkChain, Bool.and_eq_true] at list
  exact single_of_check batch list.1.1

/-- Every selector that occurs in a listed token register belongs to a listed row. -/
private theorem selector_listed (sel : Nat) (mem : sel ∈ sources.map (·.selector) ++ sinks.map (·.selector)) :
    ∃ m ∈ rows, m.selector = sel := by
  have : ∀ sel ∈ sources.map (·.selector) ++ sinks.map (·.selector), ∃ m ∈ rows, m.selector = sel := by decide
  exact this sel mem

/-- A counted token of one of the four tables comes from a listed register. -/
private theorem chain_event (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {s : Site} {msg : List F} {m tab : F}
    (h : Emits key params pvs traces s ((225, msg), m)) (nonzero : m ≠ 0)
    (at_ : msg[2]? = some tab) (listed : tab ∈ tabs) :
    ∃ r, (∃ t ∈ sources, m = -1 ∧ s = ⟨242, s.row, t.register⟩ ∧
        Selected key pvs traces t.selector s.row r ∧ msg = t.message.map (total params r)) ∨
      (∃ t ∈ sinks, m = 1 ∧ s = ⟨242, s.row, t.register⟩ ∧
        Selected key pvs traces t.selector s.row r ∧ msg = t.message.map (total params r)) := by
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
  have route := List.all_eq_true.mp (List.all_eq_true.mp list.1.2 a mem) _ itAt
  simp only [bus, bne_self_eq_false, Bool.false_or, own, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true] at route
  obtain ⟨air, route⟩ := route
  obtain ⟨air', j, n⟩ := s
  simp only at id place route
  have : air' = 242 := id.symm.trans air
  subst this
  refine ⟨r, ?_⟩
  rcases route with ⟨t, among, rfl, rfl⟩ | ⟨t, among, rfl, rfl⟩
  · obtain ⟨row, rowMem, sel⟩ := selector_listed t.selector
      (List.mem_append_left _ (List.mem_map_of_mem among))
    have count : -cell r.cur t.selector = m := count
    have live := (sel ▸ selector_bit batch checked rowMem place).resolve_left fun z => nonzero (by
      rw [← count, z]; rfl)
    exact .inl ⟨t, among, by rw [← count, live], rfl, ⟨a, place, live⟩, msgEq.symm⟩
  · obtain ⟨row, rowMem, sel⟩ := selector_listed t.selector
      (List.mem_append_right _ (List.mem_map_of_mem among))
    have count : cell r.cur t.selector = m := count
    have live := (sel ▸ selector_bit batch checked rowMem place).resolve_left fun z => nonzero
      (count.symm.trans z)
    exact .inr ⟨t, among, count.symm.trans live, rfl, ⟨a, place, live⟩, msgEq.symm⟩

/-- The three kinds of rows that provide a token. -/
inductive Origin (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) (sum : F) (s : Site) : Prop where
  | root (t : Root) (r : Frame) (listed : t ∈ roots) (site : s = ⟨242, s.row, t.start⟩)
      (row : Selected key pvs traces 0 s.row r)
      (coord : x = ⟨cell r.cur 56, cell r.cur 80, t.tab, 0, 0⟩) (zero : sum = 0)
  | next (e : Entry) (r : Frame) (listed : e ∈ entries) (site : s = ⟨242, s.row, e.give⟩)
      (row : Selected key pvs traces e.selector s.row r)
      (coord : x = { e.coord params r with index := 1 + cell r.cur e.index }) (total_ : sum = total params r e.total)
  | child (t : Child) (r : Frame) (listed : t ∈ children) (site : s = ⟨242, s.row, t.start⟩)
      (row : Selected key pvs traces t.entry.selector s.row r) (coord : x = t.coord r 0) (zero : sum = 0)

/-- The three kinds of rows that request a token. -/
inductive Use (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) (sum : F) (s : Site) : Prop where
  | root (t : Root) (r : Frame) (listed : t ∈ roots) (site : s = ⟨242, s.row, t.stop⟩)
      (row : Selected key pvs traces 1 s.row r)
      (coord : x = ⟨cell r.cur 56, cell r.cur 63, t.tab, 0, cell r.cur t.count⟩)
      (total_ : sum = total params r t.sum)
  | take (e : Entry) (r : Frame) (listed : e ∈ entries) (site : s = ⟨242, s.row, e.take⟩)
      (row : Selected key pvs traces e.selector s.row r) (coord : x = e.coord params r)
      (total_ : sum = total params r e.sum)
  | child (t : Child) (r : Frame) (listed : t ∈ children) (site : s = ⟨242, s.row, t.stop⟩)
      (row : Selected key pvs traces t.entry.selector s.row r) (coord : x = t.coord r (cell r.cur t.count))
      (zero : sum = 0)

private theorem coord_eq {x y : Coord} {a b : F} (h : x.message a = y.message b) : x = y ∧ a = b := by
  obtain ⟨_, _, _, _, _⟩ := x
  obtain ⟨_, _, _, _, _⟩ := y
  simp only [Coord.message, List.cons.injEq, true_and, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem Provided.origin {x : Coord} {sum : F} {s : Site} (h : Provided key params pvs traces x sum s)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (listed : x.tab ∈ tabs) : Origin key params pvs traces x sum s := by
  obtain ⟨r, ⟨t, among, _, site, row, msg⟩ | ⟨_, _, one, _⟩⟩ :=
    chain_event batch checked h (by decide) rfl listed
  · simp only [sources, List.mem_append, List.mem_map] at among
    rcases among with (⟨t, among, rfl⟩ | ⟨e, among, rfl⟩) | ⟨t, among, rfl⟩
    · obtain ⟨coord, zero⟩ := coord_eq (y := ⟨cell r.cur 56, cell r.cur 80, t.tab, 0, 0⟩) (b := 0) msg
      exact .root t r among site row coord zero
    · obtain ⟨coord, sum_⟩ := coord_eq
        (y := { e.coord params r with index := 1 + cell r.cur e.index }) (b := total params r e.total) msg
      exact .next e r among site row coord sum_
    · obtain ⟨coord, zero⟩ := coord_eq (y := t.coord r 0) (b := 0) msg
      exact .child t r among site row coord zero
  · exact absurd one (by decide)

theorem Taken.use {x : Coord} {sum : F} {s : Site} (h : Taken key params pvs traces x sum s)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (listed : x.tab ∈ tabs) : Use key params pvs traces x sum s := by
  obtain ⟨r, ⟨_, _, one, _⟩ | ⟨t, among, _, site, row, msg⟩⟩ :=
    chain_event batch checked h (by decide) rfl listed
  · exact absurd one (by decide)
  · simp only [sinks, List.mem_append, List.mem_map] at among
    rcases among with (⟨t, among, rfl⟩ | ⟨e, among, rfl⟩) | ⟨t, among, rfl⟩
    · obtain ⟨coord, sum_⟩ := coord_eq
        (y := ⟨cell r.cur 56, cell r.cur 63, t.tab, 0, cell r.cur t.count⟩) (b := total params r t.sum) msg
      exact .root t r among site row coord sum_
    · obtain ⟨coord, sum_⟩ := coord_eq (y := e.coord params r) (b := total params r e.sum) msg
      exact .take e r among site row coord sum_
    · obtain ⟨coord, zero⟩ := coord_eq (y := t.coord r (cell r.cur t.count)) (b := 0) msg
      exact .child t r among site row coord zero

private theorem register_at (checked : checkInventory key = true) {a : Air}
    (airAt : key.circuit.airs[242]? = some a) :
    (∀ s ∈ sources, a.interactions[s.register]? = some s.interaction) ∧
      ∀ s ∈ sinks, a.interactions[s.register]? = some s.interaction := by
  have list := chain_check checked
  simp only [checkChain, Bool.and_eq_true, airAt, Option.any_some, List.all_eq_true, decide_eq_true_eq] at list
  exact list.2

private theorem Selected.gives {j : Nat} {r : Frame} {t : Source} (h : Selected key pvs traces t.selector j r)
    (checked : checkInventory key = true) (listed : t ∈ sources) :
    Emits key params pvs traces ⟨242, j, t.register⟩ ((225, t.message.map (total params r)), -1) := by
  obtain ⟨a, at_, live⟩ := h
  refine ⟨a, r, t.interaction, at_, (register_at checked at_.1).1 t listed, ?_⟩
  simp only [emit, Source.interaction, total, live]

private theorem Selected.takes {j : Nat} {r : Frame} {t : Sink} (h : Selected key pvs traces t.selector j r)
    (checked : checkInventory key = true) (listed : t ∈ sinks) :
    Emits key params pvs traces ⟨242, j, t.register⟩ ((225, t.message.map (total params r)), 1) := by
  obtain ⟨a, at_, live⟩ := h
  refine ⟨a, r, t.interaction, at_, (register_at checked at_.1).2 t listed, ?_⟩
  simp only [emit, Sink.interaction, total, live]

theorem entry_takes (checked : checkInventory key = true) {e : Entry} (listed : e ∈ entries)
    {j : Nat} {r : Frame} (h : Selected key pvs traces e.selector j r) :
    Taken key params pvs traces (e.coord params r) (total params r e.sum) ⟨242, j, e.take⟩ :=
  Selected.takes (t := .take e) h checked (by simp [sinks, listed])

theorem entry_gives (checked : checkInventory key = true) {e : Entry} (listed : e ∈ entries)
    {j : Nat} {r : Frame} (h : Selected key pvs traces e.selector j r) :
    Provided key params pvs traces { e.coord params r with index := 1 + cell r.cur e.index }
      (total params r e.total) ⟨242, j, e.give⟩ :=
  Selected.gives (t := .next e) h checked (by simp [sources, listed])

theorem child_takes (checked : checkInventory key = true) {t : Child} (listed : t ∈ children)
    {j : Nat} {r : Frame} (h : Selected key pvs traces t.entry.selector j r) :
    Taken key params pvs traces (t.coord r (cell r.cur t.count)) 0 ⟨242, j, t.stop⟩ :=
  Selected.takes (t := .child t) h checked (by simp [sinks, listed])

theorem root_takes (checked : checkInventory key = true) {t : Root} (listed : t ∈ roots)
    {j : Nat} {r : Frame} (h : Selected key pvs traces 1 j r) :
    Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 63, t.tab, 0, cell r.cur t.count⟩
      (total params r t.sum) ⟨242, j, t.stop⟩ :=
  Selected.takes (t := .root t) h checked (by simp [sinks, listed])

theorem root_gives (checked : checkInventory key = true) {t : Root} (listed : t ∈ roots)
    {j : Nat} {r : Frame} (h : Selected key pvs traces 0 j r) :
    Provided key params pvs traces ⟨cell r.cur 56, cell r.cur 80, t.tab, 0, 0⟩ 0 ⟨242, j, t.start⟩ :=
  Selected.gives (t := .root t) h checked (by simp [sources, listed])

/-- The index of an entry is a checked natural. -/
theorem index_bound (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {e : Entry} (listed : e ∈ entries) {j : Nat} {r : Frame}
    (h : Selected key pvs traces e.selector j r) : (cell r.cur e.index).val < 2 ^ 28 := by
  have found : ∀ e ∈ entries, ∃ m ∈ rows, m.selector = e.selector ∧ natural m.selector e.index ∈ m.splits := by
    decide
  obtain ⟨m, mem, sel, split⟩ := found e listed
  exact (h.row batch checked mem sel).active.natBound split

theorem succ_val {i : F} (bound : i.val < 2 ^ 28) : (1 + i).val = i.val + 1 := by
  rw [Fin.val_add]
  change (1 + i.val) % 2013265921 = _
  omega

private theorem add_left_inj {i j : F} (h : 1 + i = 1 + j) : i = j := by grind

/-- The same site has one message. -/
theorem Emits.event_eq {s : Site} {e e' : Event} (h : Emits key params pvs traces s e)
    (h' : Emits key params pvs traces s e') : e = e' := by
  obtain ⟨_, _, _, at1, it1, eq1⟩ := h
  obtain ⟨_, _, _, at2, it2, eq2⟩ := h'
  obtain ⟨rfl, rfl⟩ := at1.unique at2
  cases Option.some.inj (it1.symm.trans it2)
  exact eq1.symm.trans eq2

/-- One site at most provides a token at this position. -/
def Once (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) : Prop :=
  ∀ ⦃s s' : Site⦄ ⦃a a' : F⦄, Provided key params pvs traces x a s → Provided key params pvs traces x a' s' → s = s'

/-- With one provider at a position there is one request there. -/
theorem Once.taken {x : Coord} (once : Once key params pvs traces x)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {s s' : Site} {a a' : F} (h : Taken key params pvs traces x a s) (h' : Taken key params pvs traces x a' s') :
    s = s' ∧ a = a' := by
  have single := chain_single batch checked
  obtain ⟨p, give⟩ := provided_of_requested batch single (by decide) h
  obtain ⟨p', give'⟩ := provided_of_requested batch single (by decide) h'
  cases once give give'
  have same := (coord_eq (congrArg (fun e : Event => e.1.2) (give.event_eq give'))).2
  subst same
  exact ⟨request_unique batch single (by decide) (fun _ _ g g' => once g g') h h', rfl⟩

private theorem entry_of_take : ∀ e ∈ entries, ∀ e' ∈ entries, e.take = e'.take → e = e' := by decide

/-- Uniqueness at index zero extends to every index of the table. -/
private theorem once_of_start (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p : F} (listed : tab ∈ tabs)
    (start : Once key params pvs traces ⟨b, f, tab, p, 0⟩) (i : F) :
    Once key params pvs traces ⟨b, f, tab, p, i⟩ := by
  induction n : i.val generalizing i with
  | zero =>
    have : i = 0 := Fin.ext n
    exact this ▸ start
  | succ n ih =>
    intro s s' a a' h h'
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
        have same : e.coord params r = ⟨b, f, tab, p, cell r.cur e.index⟩ := by
          have h1 := congrArg Coord.block coord
          have h2 := congrArg Coord.first coord
          have h3 := congrArg Coord.tab coord
          have h4 := congrArg Coord.parent coord
          simp only [Entry.coord] at h1 h2 h3 h4 ⊢
          rw [h1, h2, h3, h4]
        have same' : e'.coord params r' = ⟨b, f, tab, p, cell r.cur e.index⟩ := by
          have h1 := congrArg Coord.block coord'
          have h2 := congrArg Coord.first coord'
          have h3 := congrArg Coord.tab coord'
          have h4 := congrArg Coord.parent coord'
          simp only [Entry.coord] at h1 h2 h3 h4 ⊢
          rw [h1, h2, h3, h4, add_left_inj (here.symm.trans there)]
        have older := ih (cell r.cur e.index) (by
          have := succ_val bound
          rw [← here] at this
          omega)
        have both := (older.taken batch checked (same ▸ entry_takes checked mem row)
          (same' ▸ entry_takes checked mem' row')).1
        have eq := entry_of_take e mem e' mem' (congrArg Site.register both)
        subst eq
        rw [site, site', (Site.mk.inj both).2.1]

private theorem start_cases {x : Coord} (zero : x.index = 0) {sum : F} {s : Site}
    (h : Provided key params pvs traces x sum s)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (listed : x.tab ∈ tabs) :
    (∃ t ∈ roots, ∃ r, s = ⟨242, s.row, t.start⟩ ∧ Selected key pvs traces 0 s.row r ∧
      x = ⟨cell r.cur 56, cell r.cur 80, t.tab, 0, 0⟩) ∨
    (∃ t ∈ children, ∃ r, s = ⟨242, s.row, t.start⟩ ∧ Selected key pvs traces t.entry.selector s.row r ∧
      x = t.coord r 0) := by
  cases h.origin batch checked listed with
  | root t r mem site row coord _ => exact .inl ⟨t, mem, r, site, row, coord⟩
  | child t r mem site row coord _ => exact .inr ⟨t, mem, r, site, row, coord⟩
  | next e r mem site row coord _ =>
    have bound := index_bound batch checked mem row
    have here : x.index = 1 + cell r.cur e.index := congrArg Coord.index coord
    have := succ_val bound
    rw [← here, zero] at this
    exact absurd this (by simp)

/-- The tables that the header row starts, and those that an entry row starts. -/
def tops : List F := [0, 2]
def nesteds : List F := [1, 3]

theorem tops_listed {tab : F} (h : tab ∈ tops) : tab ∈ tabs := by
  simp only [tops, tabs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  grind

theorem nesteds_listed {tab : F} (h : tab ∈ nesteds) : tab ∈ tabs := by
  simp only [nesteds, tabs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  grind

private theorem tabs_cases {tab : F} (h : tab ∈ tabs) : tab ∈ tops ∨ tab ∈ nesteds := by
  simp only [tops, nesteds, tabs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  grind

/-- The member and recursor tables of a header have one entry at each index. -/
private theorem once_root (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p : F} (top : tab ∈ tops) (i : F) :
    Once key params pvs traces ⟨b, f, tab, p, i⟩ := by
  have listed : tab ∈ tabs := tops_listed top
  have noChild : ∀ t ∈ children, t.tab ≠ tab := fun t mem eq =>
    (by decide : ∀ t ∈ children, t.tab ∉ tops) t mem (eq ▸ top)
  refine once_of_start batch checked listed ?_ i
  intro s s' a a' h h'
  rcases start_cases rfl h batch checked listed with ⟨t, mem, r, site, row, coord⟩ | ⟨t, mem, r, _, _, coord⟩
  · rcases start_cases rfl h' batch checked listed with ⟨t', mem', r', site', row', coord'⟩ | ⟨t, mem, r, _, _, coord⟩
    · simp only [Coord.mk.injEq] at coord coord'
      have eq : t = t' := (by decide : ∀ t ∈ roots, ∀ t' ∈ roots, t.tab = t'.tab → t = t') t mem t' mem'
        (coord.2.2.1.symm.trans coord'.2.2.1)
      subst eq
      rw [site, site', hdr_unique batch checked (row.row batch checked (m := hdr) (by simp [rows]) rfl)
        (row'.row batch checked (m := hdr) (by simp [rows]) rfl) (coord.2.1.symm.trans coord'.2.1)]
    · exact absurd (congrArg Coord.tab coord).symm (noChild t mem)
  · exact absurd (congrArg Coord.tab coord).symm (noChild t mem)

/-- The constructor and rule tables have one entry at each index of each parent. -/
private theorem once_child (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p : F} (nested : tab ∈ nesteds) (i : F) :
    Once key params pvs traces ⟨b, f, tab, p, i⟩ := by
  have listed : tab ∈ tabs := nesteds_listed nested
  have noRoot : ∀ t ∈ roots, t.tab ≠ tab := fun t mem eq =>
    (by decide : ∀ t ∈ roots, t.tab ∉ nesteds) t mem (eq ▸ nested)
  refine once_of_start batch checked listed ?_ i
  intro s s' a a' h h'
  rcases start_cases rfl h batch checked listed with ⟨t, mem, r, _, _, coord⟩ | ⟨t, mem, r, site, row, coord⟩
  · exact absurd (congrArg Coord.tab coord).symm (noRoot t mem)
  rcases start_cases rfl h' batch checked listed with ⟨t, mem, r, _, _, coord⟩ | ⟨t', mem', r', site', row', coord'⟩
  · exact absurd (congrArg Coord.tab coord).symm (noRoot t mem)
  simp only [Child.coord, Coord.mk.injEq] at coord coord'
  have tables := (by decide : ∀ t ∈ children, t.entry ∈ entries ∧ t.entry.tab ∈ tops ∧
    t.entry.parent = k 0)
  have facts := tables t mem
  have facts' := tables t' mem'
  have sameTab : t.entry.tab = t'.entry.tab :=
    (by decide : ∀ t ∈ children, ∀ t' ∈ children, t.tab = t'.tab → t.entry.tab = t'.entry.tab) t mem t' mem'
      (coord.2.2.1.symm.trans coord'.2.2.1)
  have parent : t.entry.coord params r = ⟨b, f, t.entry.tab, 0, p⟩ := by
    simp only [Entry.coord, facts.2.2, total]
    rw [← coord.1, ← coord.2.1, ← coord.2.2.2.1]
  have parent' : t'.entry.coord params r' = ⟨b, f, t.entry.tab, 0, p⟩ := by
    simp only [Entry.coord, facts'.2.2, total]
    rw [← coord'.1, ← coord'.2.1, ← coord'.2.2.2.1, sameTab]
  have both := ((once_root batch checked facts.2.1 p).taken batch checked
    (parent ▸ entry_takes checked facts.1 row) (parent' ▸ entry_takes checked facts'.1 row')).1
  have entry := entry_of_take _ facts.1 _ facts'.1 (congrArg Site.register both)
  have eq : t = t' := (by decide : ∀ t ∈ children, ∀ t' ∈ children, t.entry = t'.entry → t = t') t mem t' mem' entry
  subst eq
  rw [site, site', (Site.mk.inj both).2.1]

/-- One register at most provides a token at each position of the four tables. -/
theorem provided_once (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (listed : x.tab ∈ tabs) :
    Once key params pvs traces x := by
  rcases tabs_cases listed with top | nested
  · exact once_root batch checked top x.index
  · exact once_child batch checked nested x.index

/-- One register at most requests a token at each position, and the running
sum at a position is determined. -/
theorem taken_once (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (listed : x.tab ∈ tabs) {s s' : Site} {a a' : F}
    (h : Taken key params pvs traces x a s) (h' : Taken key params pvs traces x a' s') : s = s' ∧ a = a' :=
  (provided_once batch checked listed).taken batch checked h h'

/-- Two entry rows at the same position are the same row and the same rule. -/
theorem entry_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {e e' : Entry} (mem : e ∈ entries) (mem' : e' ∈ entries)
    {j j' : Nat} {r r' : Frame} (h : Selected key pvs traces e.selector j r)
    (h' : Selected key pvs traces e'.selector j' r') (same : e.coord params r = e'.coord params r') :
    e = e' ∧ j = j' ∧ r = r' := by
  have listed : e.tab ∈ tabs := (by decide : ∀ e ∈ entries, e.tab ∈ tabs) e mem
  have both := (taken_once batch checked (x := e.coord params r) listed (entry_takes checked mem h)
    (same ▸ entry_takes checked mem' h')).1
  have row : j = j' := congrArg Site.row both
  subst row
  exact ⟨entry_of_take e mem e' mem' (congrArg Site.register both), rfl, h.frame_eq h'⟩

/-! ## Coverage -/

/-- An entry row at a position. -/
def EntryAt (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (x : Coord) : Prop :=
  ∃ e ∈ entries, ∃ j r, Selected key pvs traces e.selector j r ∧ e.coord params r = x

/-- Below a requested token every index has an entry. -/
theorem entry_below (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p i : F} (listed : tab ∈ tabs) {s : Site} {a : F}
    (h : Taken key params pvs traces ⟨b, f, tab, p, i⟩ a s) {n : F} (lt : n.val < i.val) :
    EntryAt key params pvs traces ⟨b, f, tab, p, n⟩ := by
  induction m : i.val generalizing i s a with
  | zero => omega
  | succ m ih =>
    obtain ⟨s', give⟩ := provided_of_requested batch (chain_single batch checked) (by decide) h
    have nonzero : i ≠ 0 := by rintro rfl; exact absurd m (by simp)
    cases Provided.origin give batch checked listed with
    | root t r _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | child t r _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | next e r mem _ row coord _ =>
      have here : i = 1 + cell r.cur e.index := congrArg Coord.index coord
      have val := succ_val (index_bound batch checked mem row)
      rw [← here] at val
      have same : e.coord params r = ⟨b, f, tab, p, cell r.cur e.index⟩ := by
        have h1 := congrArg Coord.block coord
        have h2 := congrArg Coord.first coord
        have h3 := congrArg Coord.tab coord
        have h4 := congrArg Coord.parent coord
        simp only [Entry.coord] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]
      by_cases last : n = cell r.cur e.index
      · exact ⟨e, mem, _, r, row, last ▸ same⟩
      · have : n.val ≠ (cell r.cur e.index).val := fun eq => last (Fin.ext eq)
        exact ih (same ▸ entry_takes checked mem row) (by omega) (by omega)

/-- A closed table has no entry at or above its count. -/
theorem entry_lt (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p i n : F} (listed : tab ∈ tabs) {s : Site} {a : F}
    (stop : Taken key params pvs traces ⟨b, f, tab, p, n⟩ a s)
    (closes : ∀ e ∈ entries, s.register ≠ e.take)
    (entry : EntryAt key params pvs traces ⟨b, f, tab, p, i⟩) : i.val < n.val := by
  by_contra ge
  have at_ : EntryAt key params pvs traces ⟨b, f, tab, p, n⟩ := by
    by_cases same : n = i
    · exact same ▸ entry
    · obtain ⟨e, mem, j, r, row, coord⟩ := entry
      have : n.val ≠ i.val := fun eq => same (Fin.ext eq)
      exact entry_below batch checked listed (coord ▸ entry_takes checked mem row) (by omega)
  obtain ⟨e, mem, j, r, row, coord⟩ := at_
  exact closes e mem (congrArg Site.register
    (taken_once batch checked listed stop (coord ▸ entry_takes checked mem row)).1)

/-- A started table is closed: by the close row for a top-level table, by
its parent for the others. Entry indices are 28-bit naturals, so the entry
rows cannot continue past `2^28`. -/
theorem table_closes (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p : F} (listed : tab ∈ tabs) {s : Site} {a : F}
    (start : Provided key params pvs traces ⟨b, f, tab, p, 0⟩ a s) :
    ∃ i a' s', Taken key params pvs traces ⟨b, f, tab, p, i⟩ a' s' ∧ ∀ e ∈ entries, s'.register ≠ e.take := by
  by_contra never
  have all : ∀ n : Nat, n ≤ 2 ^ 28 → EntryAt key params pvs traces ⟨b, f, tab, p, ofNat n⟩ := by
    have step : ∀ {i : F} {a : F} {s : Site}, Provided key params pvs traces ⟨b, f, tab, p, i⟩ a s →
        EntryAt key params pvs traces ⟨b, f, tab, p, i⟩ := by
      intro i a s give
      obtain ⟨s', take⟩ := requested_of_provided batch (chain_single batch checked) (by decide) give
      cases Taken.use take batch checked listed with
      | take e r mem _ row coord _ => exact ⟨e, mem, _, r, row, coord.symm⟩
      | root t r mem site row coord _ =>
        refine (never ⟨i, a, s', take, fun e he eq => ?_⟩).elim
        rw [site] at eq
        exact (by decide : ∀ t ∈ roots, ∀ e ∈ entries, t.stop ≠ e.take) t mem e he eq
      | child t r mem site row coord _ =>
        refine (never ⟨i, a, s', take, fun e he eq => ?_⟩).elim
        rw [site] at eq
        exact (by decide : ∀ t ∈ children, ∀ e ∈ entries, t.stop ≠ e.take) t mem e he eq
    intro n
    induction n with
    | zero => intro _; exact step start
    | succ n ih =>
      intro le
      obtain ⟨e, mem, j, r, row, coord⟩ := ih (by omega)
      have give := entry_gives (params := params) checked mem row
      rw [coord] at give
      have here : cell r.cur e.index = ofNat n := congrArg Coord.index coord
      have next : 1 + cell r.cur e.index = ofNat (n+1) := by
        apply Fin.ext
        rw [here, Fin.val_add]
        simp only [ofNat, Fin.val_ofNat]
        change (1 + n % 2013265921) % 2013265921 = _
        omega
      rw [next] at give
      exact step give
  obtain ⟨e, mem, j, r, row, coord⟩ := all (2 ^ 28) (Nat.le_refl _)
  have bound := index_bound batch checked mem row
  rw [show cell r.cur e.index = ofNat (2 ^ 28) from congrArg Coord.index coord] at bound
  exact absurd bound (by decide)

end VLean.K.Nested.Header
