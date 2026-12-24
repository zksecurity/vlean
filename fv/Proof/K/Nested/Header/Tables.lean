import Proof.K.Nested.Header.Chain

/-! The ordered tables of a header row.

Every entry row provides its contents on bus 226, 227, 228 or 229 and its
position is part of the message. The tables are the lists of these messages
in the order of their indices. A unit read of one of the buses, or of the
scalar header on bus 222, equals the entry of the list at its index. -/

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

/-! ## Providers of the unit reads -/

private theorem buses_listed : ∀ x ∈ buses, ∀ m ∈ x.2, m ∈ rows := by
  simp [buses, bus222, bus223, bus226, bus227, bus228, bus229, rows]

/-- A unit read of one of the header buses has a listed row as its provider. -/
theorem row_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {bus : Nat} {members : List Member} {msg : List F}
    (listed : (bus, members) ∈ buses) (internal : bus ≠ 2) (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ m ∈ members, ∃ j r, Row key params pvs traces events m j r ∧ m.message.map (total params r) = msg := by
  have routes : Judgment.Normal.checkBus key bus members = true := by
    simp only [checkInventory, Bool.and_eq_true, List.all_eq_true] at checked
    exact checked.1.1.1.1.1 _ listed
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨s, site⟩ := emits_of_mem batch.evaluation matched
  obtain ⟨a, r, it, place, id, mem, itAt, eq⟩ := site.origin batch
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have countEq : total params r it.count = count := congrArg Prod.snd eq
  obtain ⟨out, accepted, _⟩ := place.checked batch.evaluation
  have classified := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).1 a mem) it (List.fst_mem_of_mem_zipIdx itAt)
  simp only [busEq, bne_self_eq_false, Bool.false_or] at classified
  split at classified
  · have bit := Range.requestCountBit_sound classified (row_total accepted).1
    rw [countEq] at bit
    exact (bit.elim notZero notOne).elim
  · obtain ⟨m, among, hm⟩ := List.any_eq_true.mp classified
    obtain ⟨idAt, itEq⟩ := Bool.and_eq_true_iff.mp hm
    have sameIt := beq_iff_eq.mp itEq
    subst it
    have air : s.air = 242 := by
      have own : ∀ m ∈ rows, m.air = 242 := by decide
      exact (id.symm.trans (beq_iff_eq.mp idAt)).trans (own m (buses_listed _ listed m among))
    rw [air] at place
    have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 m among
    have own : m.air = 242 := (beq_iff_eq.mp idAt).symm.trans (id.trans air)
    have layout : m.matches a = true := by simpa only [own, place.1, Option.any_some] using check
    have nonzero : cell r.cur m.mult ≠ 0 := by
      intro z
      have : -cell r.cur m.mult = count := countEq
      rw [z] at this
      exact notZero this.symm
    have live := m.selected ((row_total accepted).1 m.off (m.off_mem layout)) nonzero
    exact ⟨m, among, s.row, r, row_of_selected batch checked (buses_listed _ listed m among) place live,
      congrArg (fun e : Event => e.1.2) eq⟩

/-- The scalar header read at a first rank is the message of its header row. -/
theorem header_read (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events hdr j r) {b f : F} {rest : List F}
    (sent : ((222, b :: f :: rest), (1 : F)) ∈ events) (first : f = cell r.cur 80) :
    b :: f :: rest = hdr.message.map (total params r) := by
  obtain ⟨m, among, j', r', row, msg⟩ :=
    row_of_request batch checked (members := bus222) (by simp [buses]) (by decide) sent
  simp only [bus222, List.mem_singleton] at among
  subst among
  have same : cell r'.cur 80 = f := by
    simp only [hdr, member, List.map_cons, total, List.cons.injEq] at msg
    exact msg.2.1
  have rowEq := hdr_unique batch checked row h (same.trans first)
  subst rowEq
  rw [← msg, row.frame_eq h]

/-- The same for the header arrays. -/
theorem header_arrays_read (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events hdr j r) {b f : F} {rest : List F}
    (sent : ((223, b :: f :: rest), (1 : F)) ∈ events) (first : f = cell r.cur 80) :
    b :: f :: rest = hdrArrays.message.map (total params r) := by
  obtain ⟨m, among, j', r', row, msg⟩ :=
    row_of_request batch checked (members := bus223) (by simp [buses]) (by decide) sent
  simp only [bus223, List.mem_singleton] at among
  subst among
  have same : cell r'.cur 80 = f := by
    simp only [hdrArrays, List.map_cons, total, List.cons.injEq] at msg
    exact msg.2.1
  have row' : Row key params pvs traces events hdr j' r' :=
    row.selected.row batch checked (by simp [rows]) rfl
  have rowEq := hdr_unique batch checked row' h (same.trans first)
  subst rowEq
  rw [← msg, row.frame_eq h]

/-! ## The size of a table -/

/-- One request at most closes a table. -/
theorem stop_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p i i' : F} (listed : tab ∈ tabs) {s s' : Site} {a a' : F}
    (h : Taken key params pvs traces ⟨b, f, tab, p, i⟩ a s) (closes : ∀ e ∈ entries, s.register ≠ e.take)
    (h' : Taken key params pvs traces ⟨b, f, tab, p, i'⟩ a' s') (closes' : ∀ e ∈ entries, s'.register ≠ e.take) :
    i = i' ∧ a = a' ∧ s = s' := by
  have same : i = i' := by
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val i'.val with lt | eq | lt
    · exact absurd (entry_lt batch checked listed h closes (entry_below batch checked listed h' lt)) (by omega)
    · exact eq
    · exact absurd (entry_lt batch checked listed h' closes' (entry_below batch checked listed h lt)) (by omega)
  subst same
  have both := taken_once batch checked listed h h'
  exact ⟨rfl, both.2, both.1⟩

/-- A table has an entry exactly at the indices below the index of its
closing request. -/
theorem entry_iff (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f tab p n : F} (listed : tab ∈ tabs) {s : Site} {a : F}
    (stop : Taken key params pvs traces ⟨b, f, tab, p, n⟩ a s) (closes : ∀ e ∈ entries, s.register ≠ e.take)
    (i : F) : EntryAt key params pvs traces ⟨b, f, tab, p, i⟩ ↔ i.val < n.val :=
  ⟨entry_lt batch checked listed stop closes, entry_below batch checked listed stop⟩

/-- Every header row has its close row. -/
theorem close_of_header (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events hdr j r) :
    ∃ j' r', Row key params pvs traces events close j' r' ∧ cell r'.cur 56 = cell r.cur 56 ∧
      cell r'.cur 63 = cell r.cur 80 ∧ cell r'.cur 69 = cell r.cur 99 ∧ cell r'.cur 87 = cell r.cur 124 ∧
      cell r'.cur 90 = cell r.cur 127 := by
  have start := root_gives (params := params) checked (t := memTable) (by simp [roots]) h.selected
  obtain ⟨i, a, s, take, closes⟩ := table_closes batch checked (tab := 0) (by simp [tabs]) start
  cases take.use batch checked (by simp [tabs]) with
  | take e r' mem site _ _ _ => exact absurd (by rw [site]) (closes e mem)
  | child t r' mem _ _ coord _ =>
    have : (0 : F) = t.tab := congrArg Coord.tab coord
    exact absurd this ((by decide : ∀ t ∈ children, (0 : F) ≠ t.tab) t mem)
  | root t r' _ _ row coord _ =>
    have block : cell r.cur 56 = cell r'.cur 56 := congrArg Coord.block coord
    have first : cell r.cur 80 = cell r'.cur 63 := congrArg Coord.first coord
    have row := row.row batch checked (m := close) (by simp [rows]) rfl
    have sent := row.active.request (bus := 222)
      (message := [c 56, c 63, c 102, c 99, c 84, c 72, c 69, c 87, c 75, c 93, c 78, c 81, c 90, c 96, c 105,
        c 111, c 66, c 108]) (by decide)
    have read := header_read batch checked h sent first.symm
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, _, _, _, kEq, recs, _, _, _, _, rules, _⟩ := read
    exact ⟨_, r', row, block.symm, first.symm, kEq, recs, rules⟩

/-- The member and recursor tables have the sizes of the header. -/
theorem root_entries (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events hdr j r) (i : F) :
    (EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 0, 0, i⟩ ↔ i.val < (cell r.cur 99).val) ∧
    (EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 2, 0, i⟩ ↔ i.val < (cell r.cur 124).val) := by
  obtain ⟨j', r', row, block, first, count, recs, _⟩ := close_of_header batch checked h
  have mems := root_takes (params := params) checked (t := memTable) (by simp [roots]) row.selected
  have recs_ := root_takes (params := params) checked (t := recTable) (by simp [roots]) row.selected
  have closes : ∀ t ∈ roots, ∀ e ∈ entries, t.stop ≠ e.take := by decide
  simp only [memTable, recTable, block, first, count, recs] at mems recs_
  exact ⟨entry_iff batch checked (by simp [tabs]) mems (closes memTable (by simp [roots])) i,
    entry_iff batch checked (by simp [tabs]) recs_ (closes recTable (by simp [roots])) i⟩

/-- The constructor and rule tables have the size stated by their parent. -/
theorem child_entries (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {t : Child} (listed : t ∈ children) {j : Nat} {r : Frame}
    (h : Selected key pvs traces t.entry.selector j r) (i : F) :
    EntryAt key params pvs traces (t.coord r i) ↔ i.val < (cell r.cur t.count).val :=
  entry_iff batch checked (nesteds_listed ((by decide : ∀ t ∈ children, t.tab ∈ nesteds) t listed))
    (child_takes checked listed h) ((by decide : ∀ t ∈ children, ∀ e ∈ entries, t.stop ≠ e.take) t listed) i

/-! ## Rows by position -/

/-- The provider rules of each table. -/
def kinds : List (F × List Member) := [(0, bus226), (1, bus227), (2, bus228), (3, bus229)]

/-- The position named by a message of the table. -/
def position (tab : F) : List F → Coord
  | b :: f :: x :: y :: _ => if tab = 1 ∨ tab = 3 then ⟨b, f, tab, x, y⟩ else ⟨b, f, tab, 0, x⟩
  | _ => ⟨0, 0, tab, 0, 0⟩

private theorem entry_of_member {tab : F} {ms : List Member} (kind : (tab, ms) ∈ kinds) {m : Member}
    (among : m ∈ ms) (r : Frame) :
    m ∈ rows ∧ ∃ e ∈ entries, e.selector = m.selector ∧
      e.coord params r = position tab (m.message.map (total params r)) := by
  simp only [kinds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at kind
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [bus226, bus227, bus228, bus229, List.mem_cons, List.not_mem_nil, or_false] at among
  · subst among
    exact ⟨by simp [rows], memEntry, by simp [entries], rfl, rfl⟩
  · subst among
    exact ⟨by simp [rows], ctorEntry, by simp [entries], rfl, rfl⟩
  · rcases among with rfl | rfl
    · exact ⟨by simp [rows], recOrigEntry, by simp [entries], rfl, rfl⟩
    · exact ⟨by simp [rows], recAuxEntry, by simp [entries], rfl, rfl⟩
  · rcases among with rfl | rfl
    · exact ⟨by simp [rows], ruleOrigEntry, by simp [entries], rfl, rfl⟩
    · exact ⟨by simp [rows], ruleAuxEntry, by simp [entries], rfl, rfl⟩

private theorem member_of_entry {e : Entry} (mem : e ∈ entries) (r : Frame) {tab : F} (same : e.tab = tab)
    {ms : List Member} (kind : (tab, ms) ∈ kinds) :
    ∃ m ∈ ms, m ∈ rows ∧ m.selector = e.selector ∧
      e.coord params r = position tab (m.message.map (total params r)) := by
  have find : ∀ e ∈ entries, ∀ x ∈ kinds, e.tab = x.1 → ∃ m ∈ x.2, m.selector = e.selector := by decide
  obtain ⟨m, among, sel⟩ := find e mem _ kind same
  obtain ⟨listed, e', mem', sel', coord⟩ := entry_of_member (params := params) kind among r
  have eq : e' = e := (by decide : ∀ e ∈ entries, ∀ e' ∈ entries, e.selector = e'.selector → e = e')
    e' mem' e mem (sel'.trans sel)
  exact ⟨m, among, listed, sel, eq ▸ coord⟩

theorem row_of_entry (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} {ms : List Member} (kind : (x.tab, ms) ∈ kinds)
    (h : EntryAt key params pvs traces x) :
    ∃ m ∈ ms, ∃ j r, Row key params pvs traces events m j r ∧
      position x.tab (m.message.map (total params r)) = x := by
  obtain ⟨e, mem, j, r, row, rfl⟩ := h
  obtain ⟨m, among, listed, sel, coord⟩ := member_of_entry (params := params) mem r rfl kind
  exact ⟨m, among, j, r, row.row batch checked listed sel, coord.symm⟩

theorem entry_of_row {tab : F} {ms : List Member} (kind : (tab, ms) ∈ kinds) {m : Member} (among : m ∈ ms)
    {j : Nat} {r : Frame} (h : Row key params pvs traces events m j r) :
    EntryAt key params pvs traces (position tab (m.message.map (total params r))) := by
  obtain ⟨_, e, mem, sel, coord⟩ := entry_of_member (params := params) kind among r
  exact ⟨e, mem, j, r, sel ▸ h.selected, coord⟩

/-- Two rows of a table with the same position are the same row. -/
theorem row_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {tab : F} {ms : List Member} (kind : (tab, ms) ∈ kinds)
    {m m' : Member} (among : m ∈ ms) (among' : m' ∈ ms) {j j' : Nat} {r r' : Frame}
    (h : Row key params pvs traces events m j r) (h' : Row key params pvs traces events m' j' r')
    (same : position tab (m.message.map (total params r)) = position tab (m'.message.map (total params r'))) :
    m = m' ∧ j = j' ∧ r = r' := by
  obtain ⟨_, e, mem, sel, coord⟩ := entry_of_member (params := params) kind among r
  obtain ⟨_, e', mem', sel', coord'⟩ := entry_of_member (params := params) kind among' r'
  obtain ⟨rfl, rows_⟩ := entry_unique batch checked mem mem' (sel ▸ h.selected) (sel' ▸ h'.selected)
    (coord.trans (same.trans coord'.symm))
  have distinct : ∀ x ∈ kinds, ∀ m ∈ x.2, ∀ m' ∈ x.2, m.selector = m'.selector → m = m' := by
    simp only [kinds, bus226, bus227, bus228, bus229, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨fun _ => trivial, fun _ => trivial, ⟨⟨fun _ => trivial, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun _ => trivial⟩, ⟨fun _ => trivial, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun _ => trivial⟩
  exact ⟨distinct _ kind m among m' among' (sel.symm.trans sel'), rows_⟩

/-! ## The tables -/

structure RuleData where
  ctor : F
  numFields : F
  rhs : F
  gen : F

structure RecData where
  slot : F
  numIndices : F
  target : F
  type : F
  cls : F
  gty : F
  rules : List RuleData

structure CtorData where
  slot : F
  numFields : F
  type : F
  typeR : F

structure MemData where
  slot : F
  numIndices : F
  type : F
  typeR : F
  ctors : List CtorData

structure Tables where
  members : List MemData
  recs : List RecData

/-- A live row of the table provides this message. -/
def Provides (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (ms : List Member) (msg : List F) : Prop :=
  ∃ m ∈ ms, ∃ j r, Row key params pvs traces events m j r ∧ m.message.map (total params r) = msg

def RuleData.message (x : RuleData) (b f r j : F) : List F :=
  [b, f, r, j, x.ctor, x.numFields, x.rhs, x.gen]
def RecData.message (x : RecData) (b f r count : F) : List F :=
  [b, f, r, x.slot, x.numIndices, x.target, count, x.type, x.cls, x.gty]
def CtorData.message (x : CtorData) (b f t j : F) : List F :=
  [b, f, t, j, x.slot, x.numFields, x.type, x.typeR]
def MemData.message (x : MemData) (b f t count : F) : List F :=
  [b, f, t, x.slot, x.numIndices, count, x.type, x.typeR]

structure MemAt (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (b f : F) (t : Nat) (x : MemData) : Prop where
  row : ∃ count : F, count.val = x.ctors.length ∧
    Provides key params pvs traces events bus226 (x.message b f (ofNat t) count)
  ctors : ∀ {j : Nat} {y : CtorData}, x.ctors[j]? = some y →
    Provides key params pvs traces events bus227 (y.message b f (ofNat t) (ofNat j))

structure RecAt (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (b f : F) (i : Nat) (x : RecData) : Prop where
  row : ∃ count : F, count.val = x.rules.length ∧
    Provides key params pvs traces events bus228 (x.message b f (ofNat i) count)
  rules : ∀ {j : Nat} {y : RuleData}, x.rules[j]? = some y →
    Provides key params pvs traces events bus229 (y.message b f (ofNat i) (ofNat j))

/-- The tables belong to the header row `r`: they have its sizes, and each
entry is the message of the live row at its index. -/
structure Recovers (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (r : Frame) (T : Tables) : Prop where
  members_length : T.members.length = (cell r.cur 99).val
  recs_length : T.recs.length = (cell r.cur 124).val
  members : ∀ {t : Nat} {x : MemData}, T.members[t]? = some x →
    MemAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) t x
  recs : ∀ {i : Nat} {x : RecData}, T.recs[i]? = some x →
    RecAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) i x

theorem ofNat_val (i : F) : ofNat i.val = i := by
  apply Fin.ext
  simp only [ofNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt i.isLt

theorem val_ofNat {n : Nat} {i : F} (lt : n < i.val) : (ofNat n).val = n := by
  simp only [ofNat, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans lt i.isLt)

/-- A list of the witnesses in the order of their indices. -/
theorem list_of_lt {α : Type} {P : Nat → α → Prop} (n : Nat) (h : ∀ i < n, ∃ a, P i a) :
    ∃ l : List α, l.length = n ∧ ∀ {i a}, l[i]? = some a → P i a := by
  induction n with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨l, len, all⟩ := ih fun i lt => h i (by omega)
    obtain ⟨a, last⟩ := h n (by omega)
    refine ⟨l ++ [a], by simp [len], fun {i b} at_ => ?_⟩
    by_cases lt : i < l.length
    · rw [List.getElem?_append_left lt] at at_
      exact all at_
    · rw [List.getElem?_append_right (by omega)] at at_
      have zero : i - l.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        simp only [List.length_singleton] at this
        omega
      rw [zero] at at_
      have : a = b := by simpa using at_
      have : i = n := by omega
      subst i b
      exact last

private theorem rules_of_rec (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {m : Member} (among : m ∈ bus228) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events m j r) {b f i count : F} {x : RecData}
    (msg : m.message.map (total params r) = x.message b f i count) :
    ∃ rules : List RuleData, rules.length = count.val ∧ ∀ {n : Nat} {y : RuleData}, rules[n]? = some y →
      Provides key params pvs traces events bus229 (y.message b f i (ofNat n)) := by
  have table : ∃ t ∈ children, t.entry.selector = m.selector ∧ ∀ n, t.coord r n = ⟨b, f, 3, i, n⟩ ∧
      cell r.cur t.count = count := by
    simp only [bus228, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [recOrig, recAux, member, RecData.message, List.map_cons, List.map_nil, total,
        List.cons.injEq] at msg
      obtain ⟨rfl, rfl, rfl, _, _, _, rfl, _⟩ := msg
    · exact ⟨ruleOrigTable, by simp [children], rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨ruleAuxTable, by simp [children], rfl, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨t, listed, sel, coord⟩ := table
  apply list_of_lt
  intro n lt
  have at_ := (child_entries (params := params) batch checked listed (sel ▸ h.selected) (ofNat n)).mpr
    (by rw [(coord 0).2, val_ofNat lt]; exact lt)
  rw [(coord (ofNat n)).1] at at_
  obtain ⟨m', among', j', r', row, pos⟩ := row_of_entry batch checked (ms := bus229) (by simp [kinds]) at_
  have shape : ∃ y : RuleData, m'.message.map (total params r') = y.message b f i (ofNat n) := by
    simp only [bus229, List.mem_cons, List.not_mem_nil, or_false] at among'
    rcases among' with rfl | rfl
    all_goals
      simp only [ruleOrig, ruleAux, member, List.map_cons, List.map_nil, total, position, or_true, ite_true,
        Coord.mk.injEq, true_and] at pos
      obtain ⟨rfl, rfl, rfl, last⟩ := pos
      simp only [ruleOrig, ruleAux, member, List.map_cons, List.map_nil, total, RuleData.message, ← last]
      exact ⟨⟨_, _, _, _⟩, rfl⟩
  obtain ⟨y, eq⟩ := shape
  exact ⟨y, m', among', j', r', row, eq⟩

private theorem ctors_of_mem (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events mem j r) {b f i count : F} {x : MemData}
    (msg : mem.message.map (total params r) = x.message b f i count) :
    ∃ ctors : List CtorData, ctors.length = count.val ∧ ∀ {n : Nat} {y : CtorData}, ctors[n]? = some y →
      Provides key params pvs traces events bus227 (y.message b f i (ofNat n)) := by
  simp only [mem, member, MemData.message, List.map_cons, List.map_nil, total, List.cons.injEq] at msg
  obtain ⟨rfl, rfl, rfl, _, _, rfl, _⟩ := msg
  apply list_of_lt
  intro n lt
  have at_ := (child_entries (params := params) batch checked (t := ctorTable) (by simp [children])
    h.selected (ofNat n)).mpr (by rw [val_ofNat lt]; exact lt)
  obtain ⟨m', among', j', r', row, pos⟩ := row_of_entry batch checked (ms := bus227) (by
    change ((1 : F), bus227) ∈ kinds
    simp [kinds]) at_
  simp only [bus227, List.mem_singleton] at among'
  subst among'
  simp only [ctor, member, List.map_cons, List.map_nil, total, Child.coord, ctorTable, memEntry, position,
    true_or, ite_true, Coord.mk.injEq, true_and] at pos
  obtain ⟨h1, h2, h3, h4⟩ := pos
  exact ⟨⟨cell r'.cur 232, cell r'.cur 166, cell r'.cur 273, cell r'.cur 282⟩, ctor, by simp [bus227], j', r', row, by
    simp only [ctor, member, List.map_cons, List.map_nil, total, CtorData.message, h1, h2, h3, h4]⟩

/-- Every header row has its ordered tables. -/
theorem tables_of_header (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Row key params pvs traces events hdr j r) : ∃ T, Recovers key params pvs traces events r T := by
  have mems : ∀ t < (cell r.cur 99).val, ∃ x,
      MemAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) t x := by
    intro t lt
    have at_ := (root_entries batch checked h (ofNat t)).1.mpr (by rw [val_ofNat lt]; exact lt)
    obtain ⟨m, among, j', r', row, pos⟩ := row_of_entry batch checked (ms := bus226) (by simp [kinds]) at_
    simp only [bus226, List.mem_singleton] at among
    subst among
    have pos : cell r'.cur 65 = cell r.cur 56 ∧ cell r'.cur 86 = cell r.cur 80 ∧ cell r'.cur 239 = ofNat t := by
      have different : ¬((0 : F) = 1 ∨ (0 : F) = 3) := by decide
      simpa only [mem, member, List.map_cons, List.map_nil, total, position, ite_eq_right different,
        Coord.mk.injEq, true_and] using pos
    have msg : mem.message.map (total params r') = MemData.message
        ⟨cell r'.cur 208, cell r'.cur 142, cell r'.cur 258, cell r'.cur 267, []⟩
        (cell r.cur 56) (cell r.cur 80) (ofNat t) (cell r'.cur 139) := by
      simp only [mem, member, List.map_cons, List.map_nil, total, MemData.message, pos]
    obtain ⟨ctors, len, all⟩ := ctors_of_mem batch checked row msg
    exact ⟨⟨cell r'.cur 208, cell r'.cur 142, cell r'.cur 258, cell r'.cur 267, ctors⟩,
      ⟨cell r'.cur 139, len.symm, mem, by simp [bus226], j', r', row, msg⟩, all⟩
  have recs : ∀ i < (cell r.cur 124).val, ∃ x,
      RecAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) i x := by
    intro i lt
    have at_ := (root_entries batch checked h (ofNat i)).2.mpr (by rw [val_ofNat lt]; exact lt)
    obtain ⟨m, among, j', r', row, pos⟩ := row_of_entry batch checked (ms := bus228) (by simp [kinds]) at_
    have shape : ∃ (x : RecData) (count : F),
        m.message.map (total params r') = x.message (cell r.cur 56) (cell r.cur 80) (ofNat i) count := by
      have different : ¬((2 : F) = 1 ∨ (2 : F) = 3) := by decide
      simp only [bus228, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      all_goals
        simp only [recOrig, recAux, member, List.map_cons, List.map_nil, total, position, ite_eq_right different,
          Coord.mk.injEq, true_and] at pos
        simp only [recOrig, recAux, member, List.map_cons, List.map_nil, total, RecData.message, pos]
        exact ⟨⟨_, _, _, _, _, _, []⟩, _, rfl⟩
    obtain ⟨x, count, msg⟩ := shape
    obtain ⟨rules, len, all⟩ := rules_of_rec batch checked among row msg
    exact ⟨{ x with rules }, ⟨count, len.symm, m, among, j', r', row, msg⟩, all⟩
  obtain ⟨members, memLen, memAll⟩ := list_of_lt _ mems
  obtain ⟨recs, recLen, recAll⟩ := list_of_lt _ recs
  exact ⟨⟨members, recs⟩, memLen, recLen, memAll, recAll⟩

/-! ## Reads -/

/-- A read at the position of a table entry is that entry. -/
private theorem read_eq (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {tab : F} {ms : List Member} (kind : (tab, ms) ∈ kinds)
    {msg msg' : List F} (h : Provides key params pvs traces events ms msg)
    (h' : Provides key params pvs traces events ms msg') (same : position tab msg = position tab msg') :
    msg = msg' := by
  obtain ⟨m, among, j, r, row, rfl⟩ := h
  obtain ⟨m', among', j', r', row', rfl⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := row_unique batch checked kind among among' row row' same
  rfl

private theorem read_entry {tab : F} {ms : List Member} (kind : (tab, ms) ∈ kinds) {msg : List F}
    (h : Provides key params pvs traces events ms msg) : EntryAt key params pvs traces (position tab msg) := by
  obtain ⟨m, among, j, r, row, rfl⟩ := h
  exact entry_of_row kind among row

variable {r : Frame} {j : Nat} {T : Tables}

/-- A unit read of a member opens the entry at its index. -/
theorem Recovers.member_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Row key params pvs traces events hdr j r) {t slot nIdx nCtors type typeR : F}
    (sent : ((226, [cell r.cur 56, cell r.cur 80, t, slot, nIdx, nCtors, type, typeR]), (1 : F)) ∈ events) :
    ∃ x, T.members[t.val]? = some x ∧ x.slot = slot ∧ x.numIndices = nIdx ∧ x.ctors.length = nCtors.val ∧
      x.type = type ∧ x.typeR = typeR := by
  have given : Provides key params pvs traces events bus226 _ :=
    row_of_request batch checked (by simp [buses]) (by decide) sent
  have lt := (root_entries batch checked h t).1.mp (read_entry (tab := 0) (by simp [kinds]) given)
  rw [← tables.members_length] at lt
  have at_ := List.getElem?_eq_getElem lt
  obtain ⟨count, len, row⟩ := (tables.members at_).row
  rw [ofNat_val] at row
  have eq := read_eq batch checked (tab := 0) (by simp [kinds]) row given rfl
  simp only [MemData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨h1, h2, h3, h4, h5⟩ := eq
  exact ⟨_, at_, h1, h2, by rw [← len, h3], h4, h5⟩

/-- A unit read of a constructor opens the entry at its two indices. -/
theorem Recovers.ctor_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Row key params pvs traces events hdr j r) {t n slot nF type typeR : F}
    (sent : ((227, [cell r.cur 56, cell r.cur 80, t, n, slot, nF, type, typeR]), (1 : F)) ∈ events) :
    ∃ x y, T.members[t.val]? = some x ∧ x.ctors[n.val]? = some y ∧ y.slot = slot ∧ y.numFields = nF ∧
      y.type = type ∧ y.typeR = typeR := by
  have given : Provides key params pvs traces events bus227 _ :=
    row_of_request batch checked (by simp [buses]) (by decide) sent
  -- The constructor row reads its member.
  obtain ⟨m, among, j', r', row, msg⟩ := id given
  simp only [bus227, List.mem_singleton] at among
  subst among
  have parent := row.active.request (bus := 226)
    (message := [c 56, c 77, c 263, c 118, c 115, c 112, c 142, c 151]) (by decide)
  simp only [ctor, member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg parent
  obtain ⟨h1, h2, h3, _⟩ := msg
  rw [h1, h2, h3] at parent
  obtain ⟨x, at_, _, _, _⟩ := tables.member_read batch checked h parent
  obtain ⟨count, len, memRow⟩ := (tables.members at_).row
  rw [ofNat_val] at memRow
  obtain ⟨m, among, j'', r'', row'', msg⟩ := memRow
  simp only [bus226, List.mem_singleton] at among
  subst among
  simp only [mem, member, MemData.message, List.map_cons, List.map_nil, total, List.cons.injEq] at msg
  obtain ⟨g1, g2, g3, _, _, g6, _⟩ := msg
  have lt := (child_entries (params := params) batch checked (t := ctorTable) (by simp [children])
    row''.selected n).mp (by
      have := read_entry (tab := 1) (by simp [kinds]) given
      simpa only [Child.coord, ctorTable, memEntry, g1, g2, g3, position, true_or, ite_true] using this)
  rw [show cell r''.cur ctorTable.count = count from g6, len] at lt
  have ctorAt := List.getElem?_eq_getElem lt
  have ctorRow := (tables.members at_).ctors ctorAt
  rw [ofNat_val, ofNat_val] at ctorRow
  have eq := read_eq batch checked (tab := 1) (by simp [kinds]) ctorRow given rfl
  simp only [CtorData.message, List.cons.injEq, true_and, and_true] at eq
  exact ⟨x, _, at_, ctorAt, eq⟩

/-- A unit read of a recursor opens the entry at its index. -/
theorem Recovers.rec_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Row key params pvs traces events hdr j r) {i slot nIdx tgt nRules type cls gty : F}
    (sent : ((228, [cell r.cur 56, cell r.cur 80, i, slot, nIdx, tgt, nRules, type, cls, gty]), (1 : F)) ∈ events) :
    ∃ x, T.recs[i.val]? = some x ∧ x.slot = slot ∧ x.numIndices = nIdx ∧ x.target = tgt ∧
      x.rules.length = nRules.val ∧ x.type = type ∧ x.cls = cls ∧ x.gty = gty := by
  have given : Provides key params pvs traces events bus228 _ :=
    row_of_request batch checked (by simp [buses]) (by decide) sent
  have lt := (root_entries batch checked h i).2.mp (read_entry (tab := 2) (by simp [kinds]) given)
  rw [← tables.recs_length] at lt
  have at_ := List.getElem?_eq_getElem lt
  obtain ⟨count, len, row⟩ := (tables.recs at_).row
  rw [ofNat_val] at row
  have eq := read_eq batch checked (tab := 2) (by simp [kinds]) row given rfl
  simp only [RecData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨h1, h2, h3, h4, h5⟩ := eq
  exact ⟨_, at_, h1, h2, h3, by rw [← len, h4], h5⟩

/-- A rule row provides the rule of an existing recursor. -/
private theorem rec_of_rule (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {i n : F}
    (entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 3, i, n⟩) :
    EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 2, 0, i⟩ := by
  obtain ⟨e, mem, j', r', row, coord⟩ := entry
  have take := entry_takes (params := params) checked mem row
  rw [coord] at take
  -- The rule table was started, and only the recursor row at its parent index starts it.
  have start : ∃ a s, Provided key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 3, i, 0⟩ a s := by
    by_cases zero : n = 0
    · subst zero
      exact ⟨_, provided_of_requested batch (chain_single batch checked) (by decide) take⟩
    · have below := entry_below batch checked (by simp [tabs]) take (n := 0) (by
        have : n.val ≠ 0 := fun eq => zero (Fin.ext eq)
        change 0 < n.val
        omega)
      obtain ⟨e, mem, j', r', row, coord⟩ := below
      have take := entry_takes (params := params) checked mem row
      rw [coord] at take
      exact ⟨_, provided_of_requested batch (chain_single batch checked) (by decide) take⟩
  obtain ⟨a, s, start⟩ := start
  cases start.origin batch checked (by simp [tabs]) with
  | root t r' mem _ _ coord _ =>
    have : (3 : F) = t.tab := congrArg Coord.tab coord
    exact absurd this ((by decide : ∀ t ∈ roots, (3 : F) ≠ t.tab) t mem)
  | next e r' mem _ row coord _ =>
    have here : (0 : F) = 1 + cell r'.cur e.index := congrArg Coord.index coord
    have := succ_val (index_bound batch checked mem row)
    rw [← here] at this
    exact absurd this (by simp)
  | child t r' mem _ row coord _ =>
    have tab : (3 : F) = t.tab := congrArg Coord.tab coord
    have facts := (by decide : ∀ t ∈ children, (3 : F) = t.tab →
      t.entry ∈ entries ∧ t.entry.tab = 2 ∧ t.entry.parent = k 0) t mem tab
    refine ⟨t.entry, facts.1, _, r', row, ?_⟩
    simp only [Child.coord, Coord.mk.injEq] at coord
    simp only [Entry.coord, facts.2, total, coord]

/-- A unit read of a rule opens the entry at its two indices. -/
theorem Recovers.rule_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Row key params pvs traces events hdr j r) {i n ctor nf rhs gen : F}
    (sent : ((229, [cell r.cur 56, cell r.cur 80, i, n, ctor, nf, rhs, gen]), (1 : F)) ∈ events) :
    ∃ x y, T.recs[i.val]? = some x ∧ x.rules[n.val]? = some y ∧ y.ctor = ctor ∧ y.numFields = nf ∧
      y.rhs = rhs ∧ y.gen = gen := by
  have given : Provides key params pvs traces events bus229 _ :=
    row_of_request batch checked (by simp [buses]) (by decide) sent
  have entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 3, i, n⟩ := by
    simpa only [position, or_true, ite_true] using read_entry (tab := 3) (by simp [kinds]) given
  have lt := (root_entries batch checked h i).2.mp (rec_of_rule batch checked entry)
  rw [← tables.recs_length] at lt
  have at_ := List.getElem?_eq_getElem lt
  obtain ⟨count, len, m, among, j', r', row, msg⟩ := (tables.recs at_).row
  rw [ofNat_val] at msg
  have table : ∃ t ∈ children, t.entry.selector = m.selector ∧
      t.coord r' n = ⟨cell r.cur 56, cell r.cur 80, 3, i, n⟩ ∧ cell r'.cur t.count = count := by
    simp only [bus228, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [recOrig, recAux, member, RecData.message, List.map_cons, List.map_nil, total,
        List.cons.injEq] at msg
      obtain ⟨h1, h2, h3, _, _, _, h7, _⟩ := msg
    · exact ⟨ruleOrigTable, by simp [children], rfl,
        by simp only [Child.coord, ruleOrigTable, recOrigEntry, h1, h2, h3], h7⟩
    · exact ⟨ruleAuxTable, by simp [children], rfl,
        by simp only [Child.coord, ruleAuxTable, recAuxEntry, h1, h2, h3], h7⟩
  obtain ⟨t, listed, sel, coord, countEq⟩ := table
  have ruleLt := (child_entries (params := params) batch checked listed (sel ▸ row.selected) n).mp (coord ▸ entry)
  rw [countEq, len] at ruleLt
  have ruleAt := List.getElem?_eq_getElem ruleLt
  have ruleRow := (tables.recs at_).rules ruleAt
  rw [ofNat_val, ofNat_val] at ruleRow
  have eq := read_eq batch checked (tab := 3) (by simp [kinds]) ruleRow given rfl
  simp only [RuleData.message, List.cons.injEq, true_and, and_true] at eq
  exact ⟨_, _, at_, ruleAt, eq⟩

/-! ## The running sum of the recursor table -/

private theorem add_val {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) : (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  omega

/-- The token at index `n` carries the number of rules of the recursors
before `n`. -/
private theorem rec_sum (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true) (n : Nat) :
    ∀ {i a : F} {s : Site}, i.val = n → n ≤ T.recs.length →
      Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 2, 0, i⟩ a s →
      a.val = ((T.recs.take n).map (·.rules.length)).sum := by
  have noChild : ∀ t ∈ children, (2 : F) ≠ t.tab := by decide
  induction n with
  | zero =>
    intro i a s index _ take
    obtain ⟨s', give⟩ := provided_of_requested batch (chain_single batch checked) (by decide) take
    cases Provided.origin give batch checked (by simp [tabs]) with
    | root t r' _ _ _ _ zero => simp [zero]
    | child t r' mem _ _ coord _ => exact absurd (congrArg Coord.tab coord) (noChild t mem)
    | next e r' mem _ row coord _ =>
      have here : i = 1 + cell r'.cur e.index := congrArg Coord.index coord
      have := succ_val (index_bound batch checked mem row)
      rw [← here, index] at this
      omega
  | succ n ih =>
    intro i a s index le take
    obtain ⟨s', give⟩ := provided_of_requested batch (chain_single batch checked) (by decide) take
    have nonzero : i ≠ 0 := by rintro rfl; exact absurd index (by simp)
    cases Provided.origin give batch checked (by simp [tabs]) with
    | root t r' _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | child t r' mem _ _ coord _ => exact absurd (congrArg Coord.tab coord) (noChild t mem)
    | next e r' mem _ row coord sum =>
      have here : i = 1 + cell r'.cur e.index := congrArg Coord.index coord
      have val := succ_val (index_bound batch checked mem row)
      rw [← here, index] at val
      have tab : (2 : F) = e.tab := congrArg Coord.tab coord
      have same : e.coord params r' = ⟨cell r.cur 56, cell r.cur 80, 2, 0, cell r'.cur e.index⟩ := by
        have h1 := congrArg Coord.block coord
        have h2 := congrArg Coord.first coord
        have h4 := congrArg Coord.parent coord
        simp only [Entry.coord] at h1 h2 h4 ⊢
        rw [h1, h2, ← tab, h4]
      have before := ih (i := cell r'.cur e.index) (by omega) (by omega)
        (same ▸ entry_takes (params := params) checked mem row)
      have lt : n < T.recs.length := by omega
      have at_ := List.getElem?_eq_getElem lt
      obtain ⟨count, len, provided⟩ := (tables.recs at_).row
      have index' : ofNat n = cell r'.cur e.index := by
        rw [← ofNat_val (cell r'.cur e.index)]
        congr 1
        omega
      rw [index'] at provided
      have facts : ∃ x : RecData, ∃ count', Provides key params pvs traces events bus228
            (x.message (cell r.cur 56) (cell r.cur 80) (cell r'.cur e.index) count') ∧
          (total params r' e.sum).val < 2 ^ 28 ∧ count'.val < 2 ^ 28 ∧
          total params r' e.total = total params r' e.sum + count' := by
        have cases_ : e = recOrigEntry ∨ e = recAuxEntry :=
          (by decide : ∀ e ∈ entries, (2 : F) = e.tab → e = recOrigEntry ∨ e = recAuxEntry) e mem tab
        rcases cases_ with rfl | rfl
        · have live := row.row batch checked (m := recOrig) (by simp [rows]) rfl
          simp only [Entry.coord, recOrigEntry, Coord.mk.injEq, true_and] at same
          refine ⟨⟨cell r'.cur 250, cell r'.cur 178, cell r'.cur 281, cell r'.cur 291, cell r'.cur 73,
            cell r'.cur 86, []⟩, cell r'.cur 190, ⟨recOrig, by simp [bus228], _, r', live, ?_⟩,
            live.active.natBound (col := 56) (by decide), live.active.natBound (col := 190) (by decide), rfl⟩
          simp only [recOrig, member, List.map_cons, List.map_nil, total, RecData.message, same, recOrigEntry]
        · have live := row.row batch checked (m := recAux) (by simp [rows]) rfl
          simp only [Entry.coord, recAuxEntry, Coord.mk.injEq, true_and] at same
          refine ⟨⟨cell r'.cur 208, cell r'.cur 136, cell r'.cur 239, cell r'.cur 249, cell r'.cur 73,
            cell r'.cur 86, []⟩, cell r'.cur 148, ⟨recAux, by simp [bus228], _, r', live, ?_⟩,
            live.active.natBound (col := 56) (by decide), live.active.natBound (col := 148) (by decide), rfl⟩
          simp only [recAux, member, List.map_cons, List.map_nil, total, RecData.message, same, recAuxEntry]
      obtain ⟨x, count', provided', sumBound, countBound, split⟩ := facts
      have eq := read_eq batch checked (tab := 2) (by simp [kinds]) provided provided' rfl
      simp only [RecData.message, List.cons.injEq, true_and, and_true] at eq
      rw [sum, split, add_val sumBound countBound, before, ← eq.2.2.2.1, len, List.take_add_one, at_]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_singleton]

/-- The rules of all recursors are counted by the header. -/
theorem Recovers.rules_total (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Row key params pvs traces events hdr j r) :
    (T.recs.map (·.rules.length)).sum = (cell r.cur 127).val := by
  obtain ⟨j', r', row, block, first, _, recs, rules⟩ := close_of_header batch checked h
  have take := root_takes (params := params) checked (t := recTable) (by simp [roots]) row.selected
  simp only [recTable, block, first, recs, total, rules] at take
  have sum := rec_sum tables batch checked T.recs.length tables.recs_length.symm (Nat.le_refl _) take
  rw [List.take_length] at sum
  exact sum.symm

/-! ## Uniqueness -/

private theorem list_eq {α : Type} {P : Nat → α → Prop} {xs ys : List α} (len : xs.length = ys.length)
    (hx : ∀ {i : Nat} {a : α}, xs[i]? = some a → P i a) (hy : ∀ {i : Nat} {a : α}, ys[i]? = some a → P i a)
    (once : ∀ {i a a'}, P i a → P i a' → a = a') : xs = ys := by
  apply List.ext_getElem len
  intro i h h'
  exact once (hx (List.getElem?_eq_getElem h)) (hy (List.getElem?_eq_getElem h'))

/-- A header row has one pair of tables. -/
theorem Recovers.unique {T' : Tables} (left : Recovers key params pvs traces events r T)
    (right : Recovers key params pvs traces events r T')
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true) : T = T' := by
  obtain ⟨members, recs⟩ := T
  obtain ⟨members', recs'⟩ := T'
  have mems : members = members' := by
    refine list_eq (left.members_length.trans right.members_length.symm) left.members right.members ?_
    intro t x x' h h'
    obtain ⟨count, len, row⟩ := h.row
    obtain ⟨count', len', row'⟩ := h'.row
    have eq := read_eq batch checked (tab := 0) (by simp [kinds]) row row' rfl
    obtain ⟨_, _, _, _, ctors⟩ := x
    obtain ⟨_, _, _, _, ctors'⟩ := x'
    simp only [MemData.message, List.cons.injEq, true_and, and_true] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
    congr 1
    refine list_eq (len.symm.trans len') h.ctors h'.ctors ?_
    intro n y y' g g'
    have eq := read_eq batch checked (tab := 1) (by simp [kinds]) g g' rfl
    simp only [CtorData.message, List.cons.injEq, true_and, and_true] at eq
    obtain ⟨_, _, _, _⟩ := y
    obtain ⟨_, _, _, _⟩ := y'
    simpa only [CtorData.mk.injEq] using eq
  have recs_ : recs = recs' := by
    refine list_eq (left.recs_length.trans right.recs_length.symm) left.recs right.recs ?_
    intro i x x' h h'
    obtain ⟨count, len, row⟩ := h.row
    obtain ⟨count', len', row'⟩ := h'.row
    have eq := read_eq batch checked (tab := 2) (by simp [kinds]) row row' rfl
    obtain ⟨_, _, _, _, _, _, rules⟩ := x
    obtain ⟨_, _, _, _, _, _, rules'⟩ := x'
    simp only [RecData.message, List.cons.injEq, true_and, and_true] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
    congr 1
    refine list_eq (len.symm.trans len') h.rules h'.rules ?_
    intro n y y' g g'
    have eq := read_eq batch checked (tab := 3) (by simp [kinds]) g g' rfl
    simp only [RuleData.message, List.cons.injEq, true_and, and_true] at eq
    obtain ⟨_, _, _, _⟩ := y
    obtain ⟨_, _, _, _⟩ := y'
    simpa only [RuleData.mk.injEq] using eq
  rw [mems, recs_]

end VLean.K.Nested.Header
