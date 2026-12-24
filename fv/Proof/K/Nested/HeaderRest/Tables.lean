import Proof.K.Nested.HeaderRest.Chain

/-! The ordered tables 4 to 12 of a header row.

Every entry row except the auxiliary rule row provides its contents on one
of the buses 230 to 238, and its position is part of the message. The tables
are the lists of these messages in the order of their indices, and a unit
read of one of the buses equals the entry of the list at its index. -/

set_option autoImplicit false
namespace VLean.K.Nested.HeaderRest
open Swirl Expressions
open LevelNorm (Member need natural)
open Judgment.Normal (Active)
open Header (hdr ofNat_val val_ofNat list_of_lt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-! ## Providers of the unit reads -/

/-- A live row of the table provides this message. -/
def Provides (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (ms : List Member) (msg : List F) : Prop :=
  ∃ m ∈ ms, ∃ j r, Row key params pvs traces events m j r ∧ m.message.map (total params r) = msg

private theorem buses_listed : ∀ x ∈ buses, ∀ m ∈ x.2, m ∈ rows := by
  simp [buses, bus224, bus230, bus231, bus232, bus233, bus234, bus235, bus236, bus237, bus238, bus239, rows]

/-- A unit read of one of the buses has a listed row as its provider. -/
theorem provides_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {bus : Nat} {members : List Member} {msg : List F}
    (listed : (bus, members) ∈ buses) (internal : bus ≠ 2) (sent : ((bus, msg), (1 : F)) ∈ events) :
    Provides key params pvs traces events members msg := by
  have routes := bus_check checked listed
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  obtain ⟨count, matched, notZero, notOne⟩ :=
    Stores.match_local balance (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨s, site⟩ := Header.emits_of_mem batch.evaluation matched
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
    have air : s.air = m.air := id.symm.trans (beq_iff_eq.mp idAt)
    rw [air] at place
    have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp routes).2 m among
    have layout : m.matches a = true := by simpa only [place.1, Option.any_some] using check
    have nonzero : cell r.cur m.mult ≠ 0 := by
      intro z
      have : -cell r.cur m.mult = count := countEq
      rw [z] at this
      exact notZero this.symm
    have live := m.selected ((row_total accepted).1 m.off (m.off_mem layout)) nonzero
    exact ⟨m, among, s.row, r, row_of_selected batch checked (buses_listed _ listed m among) ⟨a, place, live⟩,
      congrArg (fun e : Event => e.1.2) eq⟩

/-! ## Rows by position -/

/-- The provider rules of each table. The rule table of an auxiliary (13)
has no provider at its index. -/
def tableRows : List (F × List Member) :=
  [(4, bus230), (5, bus231), (6, bus232), (7, bus233), (8, bus234), (9, bus235), (10, bus238), (11, bus236),
    (12, bus237)]

def topPosition (tab : F) : List F → Coord
  | b :: f :: i :: _ => ⟨b, f, tab, 0, 0, i⟩
  | _ => ⟨0, 0, tab, 0, 0, 0⟩

def nestedPosition (tab : F) : List F → Coord
  | b :: f :: p :: i :: _ => ⟨b, f, tab, p, 0, i⟩
  | _ => ⟨0, 0, tab, 0, 0, 0⟩

def deepPosition (tab : F) : List F → Coord
  | b :: f :: p :: q :: i :: _ => ⟨b, f, tab, p, q, i⟩
  | _ => ⟨0, 0, tab, 0, 0, 0⟩

/-- The position named by a message of the table. -/
def position (tab : F) : List F → Coord :=
  if tab = 9 then deepPosition tab
  else if tab = 5 ∨ tab = 7 ∨ tab = 8 ∨ tab = 12 then nestedPosition tab else topPosition tab

private theorem entry_of_member {tab : F} {ms : List Member} (kind : (tab, ms) ∈ tableRows) {m : Member}
    (among : m ∈ ms) (r : Frame) :
    m ∈ rows ∧ ∃ e ∈ entries, (e.air = m.air ∧ e.selector = m.selector) ∧
      e.coord params r = position tab (m.message.map (total params r)) := by
  simp only [tableRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at kind
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [bus230, bus231, bus232, bus233, bus234, bus235, bus236, bus237, bus238, List.mem_cons,
      List.not_mem_nil, or_false] at among
  · rcases among with rfl | rfl
    · exact ⟨by simp [rows], slotMotiveEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨by simp [rows], slotMinorEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
  all_goals subst among
  · exact ⟨by simp [rows], ihEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨by simp [rows], clsEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨by simp [rows], clsCtorEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨by simp [rows], genCtorEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨by simp [rows], kindEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨by simp [rows], auxEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨by simp [rows], tblEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨by simp [rows], tblBodyEntry, by simp [entries], ⟨rfl, rfl⟩, rfl⟩

private theorem entry_of_selector : ∀ e ∈ entries, ∀ e' ∈ entries, e.air = e'.air → e.selector = e'.selector →
    e = e' := by decide

theorem row_of_entry (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} {ms : List Member} (kind : (x.tab, ms) ∈ tableRows)
    (h : EntryAt key params pvs traces x) :
    ∃ m ∈ ms, ∃ j r, Row key params pvs traces events m j r ∧
      position x.tab (m.message.map (total params r)) = x := by
  obtain ⟨e, mem, j, r, row, rfl⟩ := h
  have find : ∀ e ∈ entries, ∀ x ∈ tableRows, e.tab = x.1 →
      ∃ m ∈ x.2, m.air = e.air ∧ m.selector = e.selector := by decide
  obtain ⟨m, among, air, sel⟩ := find e mem _ kind rfl
  obtain ⟨listed, e', mem', same, coord⟩ := entry_of_member (params := params) kind among r
  have eq := entry_of_selector e' mem' e mem (same.1.trans air) (same.2.trans sel)
  subst eq
  exact ⟨m, among, j, r, row.row batch checked listed ⟨air, sel⟩, coord.symm⟩

private theorem entry_of_row {tab : F} {ms : List Member} (kind : (tab, ms) ∈ tableRows) {m : Member}
    (among : m ∈ ms) {j : Nat} {r : Frame} (h : Row key params pvs traces events m j r) :
    EntryAt key params pvs traces (position tab (m.message.map (total params r))) := by
  obtain ⟨_, e, mem, ⟨air, sel⟩, coord⟩ := entry_of_member (params := params) kind among r
  exact ⟨e, mem, j, r, air ▸ sel ▸ h.selected, coord⟩

private theorem member_of_selector : ∀ x ∈ tableRows, ∀ m ∈ x.2, ∀ m' ∈ x.2, m.selector = m'.selector → m = m' := by
  have apart : slotMotive.selector ≠ slotMinor.selector := by decide
  simp [tableRows, bus230, bus231, bus232, bus233, bus234, bus235, bus236, bus237, bus238, apart, apart.symm]

theorem Provides.entry {tab : F} {ms : List Member} (kind : (tab, ms) ∈ tableRows) {msg : List F}
    (h : Provides key params pvs traces events ms msg) : EntryAt key params pvs traces (position tab msg) := by
  obtain ⟨m, among, j, r, row, rfl⟩ := h
  exact entry_of_row kind among row

/-- Two messages of a table at the same position are equal. -/
theorem provides_unique (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {tab : F} {ms : List Member} (kind : (tab, ms) ∈ tableRows)
    {msg msg' : List F} (h : Provides key params pvs traces events ms msg)
    (h' : Provides key params pvs traces events ms msg') (same : position tab msg = position tab msg') :
    msg = msg' := by
  obtain ⟨m, among, j, r, row, rfl⟩ := h
  obtain ⟨m', among', j', r', row', rfl⟩ := h'
  obtain ⟨_, e, mem, ⟨air, sel⟩, coord⟩ := entry_of_member (params := params) kind among r
  obtain ⟨_, e', mem', ⟨air', sel'⟩, coord'⟩ := entry_of_member (params := params) kind among' r'
  obtain ⟨rfl, _, rfl⟩ := entry_unique batch checked mem mem' (air ▸ sel ▸ row.selected)
    (air' ▸ sel' ▸ row'.selected) (coord.trans (same.trans coord'.symm))
  rw [member_of_selector _ kind m among m' among' (sel.symm.trans sel')]

/-! ## The tables -/

/-- An induction hypothesis of a minor slot. -/
structure IhData where
  field : F
  cls : F

/-- A prefix slot: a motive or a minor premise. -/
structure SlotData where
  motive : Bool
  ind : F
  lvls : F
  ds : F
  cls : F
  ctor : F
  ihs : List IhData

/-- A constructor of a class. -/
structure ClsCtorData where
  slot : F
  numFields : F

/-- A field kind of a generated constructor. -/
structure KindData where
  code : F
  target : F
  tele : F

/-- A generated constructor of a class, with its minor slot. -/
structure GenCtorData where
  slot : F
  numFields : F
  tyD : F
  tyN : F
  minor : F
  kinds : List KindData

structure ClsData where
  ind : F
  lvls : F
  ds : F
  numParams : F
  numIndices : F
  member : F
  formerTy : F
  ctors : List ClsCtorData
  gens : List GenCtorData

/-- A projection table with its bodies. -/
structure TblData where
  member : F
  ctor : F
  bodies : List F

/-- An auxiliary with its container member. -/
structure AuxData where
  container : F
  numParams : F
  numCtors : F

structure Tables where
  slots : List SlotData
  classes : List ClsData
  tables : List TblData
  auxs : List AuxData

def SlotData.code (x : SlotData) : F := if x.motive then 1 else 0

def IhData.message (x : IhData) (b f s l : F) : List F := [b, f, s, l, x.field, x.cls]
def SlotData.message (x : SlotData) (b f s count : F) : List F :=
  [b, f, s, x.code, x.ind, x.lvls, x.ds, x.cls, x.ctor, count]
def ClsCtorData.message (x : ClsCtorData) (b f i j : F) : List F := [b, f, i, j, x.slot, x.numFields]
def KindData.message (x : KindData) (b f i j n : F) : List F := [b, f, i, j, n, x.code, x.target, x.tele]
def GenCtorData.message (x : GenCtorData) (b f i j : F) : List F :=
  [b, f, i, j, x.slot, x.numFields, x.tyD, x.tyN, x.minor]
def ClsData.message (x : ClsData) (b f i count : F) : List F :=
  [b, f, i, x.ind, x.lvls, x.ds, x.numParams, x.numIndices, x.member, count, x.formerTy]
def TblData.message (x : TblData) (b f t count : F) : List F := [b, f, t, x.member, x.ctor, count]
def bodyMessage (body b f t i : F) : List F := [b, f, t, i, body]
def AuxData.message (x : AuxData) (b f a : F) : List F := [b, f, a, x.container, x.numParams, x.numCtors]

/-! ## Sizes of the nested tables -/

private theorem lift {P Q : Prop} {t : Child} {r : Frame} {x : Coord} {i n : F}
    (size : EntryAt key params pvs traces (t.coord params r i) ↔ i.val < (total params r t.count).val)
    (coord : t.coord params r i = x) (count : total params r t.count = n)
    (left : P ↔ EntryAt key params pvs traces x) (right : Q ↔ i.val < n.val) : P ↔ Q := by
  rw [left, right, ← coord, size, count]

/-- The table of induction hypotheses has the size stated by its slot. -/
theorem slot_ihs (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {x : SlotData} {b f s n : F} (h : Provides key params pvs traces events bus230 (x.message b f s n)) (l : F) :
    EntryAt key params pvs traces ⟨b, f, 5, s, 0, l⟩ ↔ l.val < n.val := by
  obtain ⟨m, among, j, r, row, msg⟩ := h
  simp only [bus230, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [slotMotive, Header.member, SlotData.message, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, _, _, _, _, _, _, rfl⟩ := msg
    exact child_entries (params := params) batch checked (t := motiveIhs) (by simp [children]) row.selected l
  · simp only [slotMinor, Header.member, SlotData.message, List.map_cons, List.map_nil, total,
      List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, _, _, _, _, _, _, rfl⟩ := msg
    exact child_entries (params := params) batch checked (t := minorIhs) (by simp [children]) row.selected l

/-- Both constructor tables of a class have the size stated by the class. -/
theorem cls_children (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {x : ClsData} {b f i n : F} (h : Provides key params pvs traces events bus232 (x.message b f i n)) (j : F) :
    (EntryAt key params pvs traces ⟨b, f, 7, i, 0, j⟩ ↔ j.val < n.val) ∧
    (EntryAt key params pvs traces ⟨b, f, 8, i, 0, j⟩ ↔ j.val < n.val) := by
  obtain ⟨m, among, j', r, row, msg⟩ := h
  simp only [bus232, List.mem_singleton] at among
  subst among
  simp only [cls, Header.member, ClsData.message, List.map_cons, List.map_nil, total,
    List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, _, _, _, _, _, _, rfl, _⟩ := msg
  exact ⟨child_entries (params := params) batch checked (t := clsCtors) (by simp [children]) row.selected j,
    child_entries (params := params) batch checked (t := genCtors) (by simp [children]) row.selected j⟩

/-- The kind table of a generated constructor has one entry for each field. -/
theorem gen_kinds (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {x : GenCtorData} {b f i j : F} (h : Provides key params pvs traces events bus234 (x.message b f i j)) (n : F) :
    EntryAt key params pvs traces ⟨b, f, 9, i, j, n⟩ ↔ n.val < x.numFields.val := by
  obtain ⟨m, among, j', r, row, msg⟩ := h
  simp only [bus234, List.mem_singleton] at among
  subst among
  simp only [genCtor, Header.member, GenCtorData.message, List.map_cons, List.map_nil, total,
    List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, _, count, _⟩ := msg
  rw [← count]
  exact child_entries (params := params) batch checked (t := kinds) (by simp [children]) row.selected n

/-- The body table has the size stated by its projection table. -/
theorem tbl_bodies (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {x : TblData} {b f t n : F} (h : Provides key params pvs traces events bus236 (x.message b f t n)) (i : F) :
    EntryAt key params pvs traces ⟨b, f, 12, t, 0, i⟩ ↔ i.val < n.val := by
  obtain ⟨m, among, j', r, row, msg⟩ := h
  simp only [bus236, List.mem_singleton] at among
  subst among
  simp only [tbl, Header.member, TblData.message, List.map_cons, List.map_nil, total,
    List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, _, _, rfl⟩ := msg
  exact child_entries (params := params) batch checked (t := bodies) (by simp [children]) row.selected i

/-! ## Messages at a position -/

private theorem slot_at (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f s : F} (h : EntryAt key params pvs traces ⟨b, f, 4, 0, 0, s⟩) :
    ∃ x n, SlotData.ihs x = [] ∧ Provides key params pvs traces events bus230 (x.message b f s n) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus230) (by simp [tableRows]) h
  have at_ := among
  simp only [bus230, List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases at_ with rfl | rfl
  · change (⟨cell r.cur 62, cell r.cur 103, 4, 0, 0, cell r.cur 195⟩ : Coord) = _ at pos
    simp only [Coord.mk.injEq, true_and] at pos
    obtain ⟨rfl, rfl, rfl⟩ := pos
    exact ⟨⟨true, _, _, _, _, _, []⟩, _, rfl, _, among, j, r, row, rfl⟩
  · change (⟨cell r.cur 62, cell r.cur 103, 4, 0, 0, cell r.cur 198⟩ : Coord) = _ at pos
    simp only [Coord.mk.injEq, true_and] at pos
    obtain ⟨rfl, rfl, rfl⟩ := pos
    exact ⟨⟨false, _, _, _, _, _, []⟩, _, rfl, _, among, j, r, row, rfl⟩

private theorem ih_at (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f s l : F} (h : EntryAt key params pvs traces ⟨b, f, 5, s, 0, l⟩) :
    ∃ x : IhData, Provides key params pvs traces events bus231 (x.message b f s l) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus231) (by simp [tableRows]) h
  have at_ := among
  simp only [bus231, List.mem_singleton] at at_
  subst at_
  change (⟨cell r.cur 56, cell r.cur 69, 5, cell r.cur 75, 0, cell r.cur 72⟩ : Coord) = _ at pos
  simp only [Coord.mk.injEq, true_and] at pos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pos
  exact ⟨⟨_, _⟩, _, among, j, r, row, rfl⟩

private theorem cls_at (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f i : F} (h : EntryAt key params pvs traces ⟨b, f, 6, 0, 0, i⟩) :
    ∃ (x : ClsData) (n : F), Provides key params pvs traces events bus232 (x.message b f i n) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus232) (by simp [tableRows]) h
  have at_ := among
  simp only [bus232, List.mem_singleton] at at_
  subst at_
  change (⟨cell r.cur 59, cell r.cur 76, 6, 0, 0, cell r.cur 66⟩ : Coord) = _ at pos
  simp only [Coord.mk.injEq, true_and] at pos
  obtain ⟨rfl, rfl, rfl⟩ := pos
  exact ⟨⟨_, _, _, _, _, _, _, [], []⟩, _, _, among, j, r, row, rfl⟩

private theorem clsCtor_at (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    {b f i j : F} (h : EntryAt key params pvs traces ⟨b, f, 7, i, 0, j⟩) :
    ∃ x : ClsCtorData, Provides key params pvs traces events bus233 (x.message b f i j) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus233) (by simp [tableRows]) h
  have at_ := among
  simp only [bus233, List.mem_singleton] at at_
  subst at_
  change (⟨cell r.cur 56, cell r.cur 66, 7, cell r.cur 63, 0, cell r.cur 69⟩ : Coord) = _ at pos
  simp only [Coord.mk.injEq, true_and] at pos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pos
  exact ⟨⟨_, _⟩, _, among, j, r, row, rfl⟩

private theorem genCtor_at (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    {b f i j : F} (h : EntryAt key params pvs traces ⟨b, f, 8, i, 0, j⟩) :
    ∃ x : GenCtorData, Provides key params pvs traces events bus234 (x.message b f i j) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus234) (by simp [tableRows]) h
  have at_ := among
  simp only [bus234, List.mem_singleton] at at_
  subst at_
  change (⟨cell r.cur 56, cell r.cur 66, 8, cell r.cur 63, 0, cell r.cur 69⟩ : Coord) = _ at pos
  simp only [Coord.mk.injEq, true_and] at pos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pos
  exact ⟨⟨_, _, _, _, _, []⟩, _, among, j, r, row, rfl⟩

private theorem kind_at (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f i j n : F} (h : EntryAt key params pvs traces ⟨b, f, 9, i, j, n⟩) :
    ∃ x : KindData, Provides key params pvs traces events bus235 (x.message b f i j n) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus235) (by simp [tableRows]) h
  have at_ := among
  simp only [bus235, List.mem_singleton] at at_
  subst at_
  change (⟨cell r.cur 27, cell r.cur 40, 9, cell r.cur 34, cell r.cur 46, cell r.cur 43⟩ : Coord) = _ at pos
  simp only [Coord.mk.injEq, true_and] at pos
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := pos
  exact ⟨⟨_, _, _⟩, _, among, j, r, row, rfl⟩

private theorem tbl_at (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f t : F} (h : EntryAt key params pvs traces ⟨b, f, 11, 0, 0, t⟩) :
    ∃ (x : TblData) (n : F), Provides key params pvs traces events bus236 (x.message b f t n) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus236) (by simp [tableRows]) h
  have at_ := among
  simp only [bus236, List.mem_singleton] at at_
  subst at_
  change (⟨cell r.cur 56, cell r.cur 87, 11, 0, 0, cell r.cur 96⟩ : Coord) = _ at pos
  simp only [Coord.mk.injEq, true_and] at pos
  obtain ⟨rfl, rfl, rfl⟩ := pos
  exact ⟨⟨_, _, []⟩, _, _, among, j, r, row, rfl⟩

private theorem body_at (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f t i : F} (h : EntryAt key params pvs traces ⟨b, f, 12, t, 0, i⟩) :
    ∃ body, Provides key params pvs traces events bus237 (bodyMessage body b f t i) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus237) (by simp [tableRows]) h
  have at_ := among
  simp only [bus237, List.mem_singleton] at at_
  subst at_
  change (⟨cell r.cur 56, cell r.cur 72, 12, cell r.cur 78, 0, cell r.cur 75⟩ : Coord) = _ at pos
  simp only [Coord.mk.injEq, true_and] at pos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pos
  exact ⟨_, _, among, j, r, row, rfl⟩

private theorem aux_at (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f a : F} (h : EntryAt key params pvs traces ⟨b, f, 10, 0, 0, a⟩) :
    ∃ x : AuxData, Provides key params pvs traces events bus238 (x.message b f a) := by
  obtain ⟨m, among, j, r, row, pos⟩ := row_of_entry batch checked (ms := bus238) (by simp [tableRows]) h
  have at_ := among
  simp only [bus238, List.mem_singleton] at at_
  subst at_
  change (⟨cell r.cur 66, cell r.cur 94, 10, 0, 0, cell r.cur 56⟩ : Coord) = _ at pos
  simp only [Coord.mk.injEq, true_and] at pos
  obtain ⟨rfl, rfl, rfl⟩ := pos
  exact ⟨⟨_, _, _⟩, _, among, j, r, row, rfl⟩

/-! ## Existence -/

/-- The slot is the live row at its index, with its ordered hypotheses. -/
structure SlotAt (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (b f : F) (s : Nat) (x : SlotData) : Prop where
  row : ∃ count : F, count.val = x.ihs.length ∧
    Provides key params pvs traces events bus230 (x.message b f (ofNat s) count)
  ihs : ∀ {l : Nat} {y : IhData}, x.ihs[l]? = some y →
    Provides key params pvs traces events bus231 (y.message b f (ofNat s) (ofNat l))

structure GenCtorAt (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (b f : F) (i j : Nat) (x : GenCtorData) : Prop where
  row : Provides key params pvs traces events bus234 (x.message b f (ofNat i) (ofNat j))
  kinds_length : x.kinds.length = x.numFields.val
  kinds : ∀ {n : Nat} {y : KindData}, x.kinds[n]? = some y →
    Provides key params pvs traces events bus235 (y.message b f (ofNat i) (ofNat j) (ofNat n))

structure ClsAt (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (b f : F) (i : Nat) (x : ClsData) : Prop where
  row : ∃ count : F, count.val = x.ctors.length ∧
    Provides key params pvs traces events bus232 (x.message b f (ofNat i) count)
  gens_length : x.gens.length = x.ctors.length
  ctors : ∀ {j : Nat} {y : ClsCtorData}, x.ctors[j]? = some y →
    Provides key params pvs traces events bus233 (y.message b f (ofNat i) (ofNat j))
  gens : ∀ {j : Nat} {y : GenCtorData}, x.gens[j]? = some y → GenCtorAt key params pvs traces events b f i j y

structure TblAt (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (b f : F) (t : Nat) (x : TblData) : Prop where
  row : ∃ count : F, count.val = x.bodies.length ∧
    Provides key params pvs traces events bus236 (x.message b f (ofNat t) count)
  bodies : ∀ {i : Nat} {body : F}, x.bodies[i]? = some body →
    Provides key params pvs traces events bus237 (bodyMessage body b f (ofNat t) (ofNat i))

/-- The tables belong to the header row `r`: they have its sizes, and each
entry is the message of the live row at its index. -/
structure Recovers (key : OracleCircuit) (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (events : List Event) (r : Frame) (T : Tables) : Prop where
  slots_length : T.slots.length = (cell r.cur 130).val
  classes_length : T.classes.length = (cell r.cur 115).val
  tables_length : T.tables.length = (cell r.cur 133).val
  auxs_length : T.auxs.length = (cell r.cur 112).val
  slots : ∀ {s : Nat} {x : SlotData}, T.slots[s]? = some x →
    SlotAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) s x
  classes : ∀ {i : Nat} {x : ClsData}, T.classes[i]? = some x →
    ClsAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) i x
  tables : ∀ {t : Nat} {x : TblData}, T.tables[t]? = some x →
    TblAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) t x
  auxs : ∀ {a : Nat} {x : AuxData}, T.auxs[a]? = some x →
    Provides key params pvs traces events bus238 (x.message (cell r.cur 56) (cell r.cur 80) (ofNat a))

/-- Every header row has its ordered tables. -/
theorem tables_of_header (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {j : Nat} {r : Frame}
    (h : Header.Row key params pvs traces events hdr j r) : ∃ T, Recovers key params pvs traces events r T := by
  have size := root_entries batch checked h
  have index : ∀ {i : Nat} {n : F}, i < n.val → (ofNat i).val < n.val := fun lt => by rw [val_ofNat lt]; exact lt
  have slots : ∀ s < (cell r.cur 130).val, ∃ x,
      SlotAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) s x := by
    intro s lt
    obtain ⟨x, n, _, row⟩ := slot_at batch checked ((size (ofNat s)).1.mpr (index lt))
    obtain ⟨ihs, len, all⟩ := list_of_lt n.val fun l lt =>
      ih_at batch checked ((slot_ihs batch checked row (ofNat l)).mpr (index lt))
    exact ⟨{ x with ihs }, ⟨n, len.symm, row⟩, all⟩
  have classes : ∀ i < (cell r.cur 115).val, ∃ x,
      ClsAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) i x := by
    intro i lt
    obtain ⟨x, n, row⟩ := cls_at batch checked ((size (ofNat i)).2.1.mpr (index lt))
    have children := fun j => cls_children batch checked row j
    obtain ⟨ctors, len, all⟩ := list_of_lt n.val fun j lt =>
      clsCtor_at batch checked ((children (ofNat j)).1.mpr (index lt))
    have gen : ∀ j < n.val, ∃ y, GenCtorAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) i j y := by
      intro j lt
      obtain ⟨y, row⟩ := genCtor_at batch checked ((children (ofNat j)).2.mpr (index lt))
      obtain ⟨ks, len, all⟩ := list_of_lt y.numFields.val fun l lt =>
        kind_at batch checked ((gen_kinds batch checked row (ofNat l)).mpr (index lt))
      exact ⟨{ y with kinds := ks }, row, len, all⟩
    obtain ⟨gens, len', all'⟩ := list_of_lt n.val gen
    exact ⟨{ x with ctors, gens }, ⟨n, len.symm, row⟩, len'.trans len.symm, all, all'⟩
  have tables : ∀ t < (cell r.cur 133).val, ∃ x,
      TblAt key params pvs traces events (cell r.cur 56) (cell r.cur 80) t x := by
    intro t lt
    obtain ⟨x, n, row⟩ := tbl_at batch checked ((size (ofNat t)).2.2.1.mpr (index lt))
    obtain ⟨bodies, len, all⟩ := list_of_lt n.val fun i lt =>
      body_at batch checked ((tbl_bodies batch checked row (ofNat i)).mpr (index lt))
    exact ⟨{ x with bodies }, ⟨n, len.symm, row⟩, all⟩
  obtain ⟨slots, h1, a1⟩ := list_of_lt _ slots
  obtain ⟨classes, h2, a2⟩ := list_of_lt _ classes
  obtain ⟨tables, h3, a3⟩ := list_of_lt _ tables
  obtain ⟨auxs, h4, a4⟩ := list_of_lt (cell r.cur 112).val fun a lt =>
    aux_at batch checked ((size (ofNat a)).2.2.2.mpr (index lt))
  exact ⟨⟨slots, classes, tables, auxs⟩, h1, h2, h3, h4, a1, a2, a3, a4⟩

/-! ## Reads -/

variable {r : Frame} {j : Nat} {T : Tables}

private theorem parent_slot (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (tab : x.tab = 5) (h : EntryAt key params pvs traces x) :
    EntryAt key params pvs traces ⟨x.block, x.first, 4, 0, 0, x.p1⟩ := by
  obtain ⟨t, mem, j, r, row, coord, _⟩ := parent_of_entry batch checked (by simp [tab, nesteds]) h
  have facts := (by decide : ∀ t ∈ children, t.tab = 5 →
    t.entry ∈ entries ∧ t.entry.tab = 4 ∧ t.deep = false ∧ t.entry.p1 = k 0 ∧ t.entry.p2 = k 0) t mem
      ((congrArg Coord.tab coord).trans tab)
  refine ⟨t.entry, facts.1, j, r, row, ?_⟩
  rw [← coord]
  simp only [Entry.coord, Child.coord, Child.p1, facts.2, Bool.false_eq_true, ite_false, total]

private theorem parent_cls (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (tab : x.tab = 7 ∨ x.tab = 8)
    (h : EntryAt key params pvs traces x) :
    EntryAt key params pvs traces ⟨x.block, x.first, 6, 0, 0, x.p1⟩ := by
  obtain ⟨t, mem, j, r, row, coord, _⟩ := parent_of_entry batch checked
    (by rcases tab with tab | tab <;> simp [tab, nesteds]) h
  have facts := (by decide : ∀ t ∈ children, t.tab = 7 ∨ t.tab = 8 →
    t.entry ∈ entries ∧ t.entry.tab = 6 ∧ t.deep = false ∧ t.entry.p1 = k 0 ∧ t.entry.p2 = k 0) t mem
      (by rw [show t.tab = x.tab from congrArg Coord.tab coord]; exact tab)
  refine ⟨t.entry, facts.1, j, r, row, ?_⟩
  rw [← coord]
  simp only [Entry.coord, Child.coord, Child.p1, facts.2, Bool.false_eq_true, ite_false, total]

private theorem parent_gen (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (tab : x.tab = 9) (h : EntryAt key params pvs traces x) :
    EntryAt key params pvs traces ⟨x.block, x.first, 8, x.p1, 0, x.p2⟩ := by
  obtain ⟨t, mem, j, r, row, coord, _⟩ := parent_of_entry batch checked (by simp [tab, nesteds]) h
  have facts := (by decide : ∀ t ∈ children, t.tab = 9 →
    t.entry ∈ entries ∧ t.entry.tab = 8 ∧ t.deep = true ∧ t.entry.p2 = k 0) t mem
      ((congrArg Coord.tab coord).trans tab)
  refine ⟨t.entry, facts.1, j, r, row, ?_⟩
  rw [← coord]
  simp only [Entry.coord, Child.coord, Child.p1, Child.p2, facts.2, ite_true, total]

private theorem parent_tbl (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {x : Coord} (tab : x.tab = 12) (h : EntryAt key params pvs traces x) :
    EntryAt key params pvs traces ⟨x.block, x.first, 11, 0, 0, x.p1⟩ := by
  obtain ⟨t, mem, j, r, row, coord, _⟩ := parent_of_entry batch checked (by simp [tab, nesteds]) h
  have facts := (by decide : ∀ t ∈ children, t.tab = 12 →
    t.entry ∈ entries ∧ t.entry.tab = 11 ∧ t.deep = false ∧ t.entry.p1 = k 0 ∧ t.entry.p2 = k 0) t mem
      ((congrArg Coord.tab coord).trans tab)
  refine ⟨t.entry, facts.1, j, r, row, ?_⟩
  rw [← coord]
  simp only [Entry.coord, Child.coord, Child.p1, facts.2, Bool.false_eq_true, ite_false, total]

private theorem slot_entry (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {s : F}
    (entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 4, 0, 0, s⟩) :
    ∃ x, T.slots[s.val]? = some x := by
  have lt := (root_entries batch checked h s).1.mp entry
  rw [← tables.slots_length] at lt
  exact ⟨_, List.getElem?_eq_getElem lt⟩

private theorem cls_entry (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i : F}
    (entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 6, 0, 0, i⟩) :
    ∃ x, T.classes[i.val]? = some x := by
  have lt := (root_entries batch checked h i).2.1.mp entry
  rw [← tables.classes_length] at lt
  exact ⟨_, List.getElem?_eq_getElem lt⟩

/-- A unit read of a slot opens the entry at its index. -/
theorem Recovers.slot_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {s motive ind lvls ds cls ctor nIhs : F}
    (sent : ((230, [cell r.cur 56, cell r.cur 80, s, motive, ind, lvls, ds, cls, ctor, nIhs]), (1 : F)) ∈ events) :
    ∃ x, T.slots[s.val]? = some x ∧ x.code = motive ∧ x.ind = ind ∧ x.lvls = lvls ∧ x.ds = ds ∧ x.cls = cls ∧
      x.ctor = ctor ∧ x.ihs.length = nIhs.val := by
  have given := provides_of_request batch checked (members := bus230) (by simp [buses]) (by decide) sent
  obtain ⟨x, at_⟩ := slot_entry tables batch checked h (given.entry (tab := 4) (by simp [tableRows]))
  obtain ⟨n, len, row⟩ := (tables.slots at_).row
  rw [ofNat_val] at row
  have eq := provides_unique batch checked (tab := 4) (by simp [tableRows]) row given rfl
  simp only [SlotData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := eq
  exact ⟨x, at_, h1, h2, h3, h4, h5, h6, by rw [← len, h7]⟩

/-- A unit read of an induction hypothesis opens the entry at its indices. -/
theorem Recovers.ih_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {s l field cls : F}
    (sent : ((231, [cell r.cur 56, cell r.cur 80, s, l, field, cls]), (1 : F)) ∈ events) :
    ∃ x y, T.slots[s.val]? = some x ∧ x.ihs[l.val]? = some y ∧ y.field = field ∧ y.cls = cls := by
  have given := provides_of_request batch checked (members := bus231) (by simp [buses]) (by decide) sent
  have entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 5, s, 0, l⟩ :=
    given.entry (tab := 5) (by simp [tableRows])
  obtain ⟨x, at_⟩ := slot_entry tables batch checked h (parent_slot batch checked rfl entry)
  obtain ⟨n, len, row⟩ := (tables.slots at_).row
  rw [ofNat_val] at row
  have lt := (slot_ihs batch checked row l).mp entry
  rw [len] at lt
  have ihAt := List.getElem?_eq_getElem lt
  have ihRow := (tables.slots at_).ihs ihAt
  rw [ofNat_val, ofNat_val] at ihRow
  have eq := provides_unique batch checked (tab := 5) (by simp [tableRows]) ihRow given rfl
  simp only [IhData.message, List.cons.injEq, true_and, and_true] at eq
  exact ⟨x, _, at_, ihAt, eq⟩

/-- A unit read of a class opens the entry at its index. -/
theorem Recovers.cls_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i ind lvls ds nPc nIdx member nCtors formerTy : F}
    (sent : ((232, [cell r.cur 56, cell r.cur 80, i, ind, lvls, ds, nPc, nIdx, member, nCtors, formerTy]),
      (1 : F)) ∈ events) :
    ∃ x, T.classes[i.val]? = some x ∧ x.ind = ind ∧ x.lvls = lvls ∧ x.ds = ds ∧ x.numParams = nPc ∧
      x.numIndices = nIdx ∧ x.member = member ∧ x.ctors.length = nCtors.val ∧ x.formerTy = formerTy := by
  have given := provides_of_request batch checked (members := bus232) (by simp [buses]) (by decide) sent
  obtain ⟨x, at_⟩ := cls_entry tables batch checked h (given.entry (tab := 6) (by simp [tableRows]))
  obtain ⟨n, len, row⟩ := (tables.classes at_).row
  rw [ofNat_val] at row
  have eq := provides_unique batch checked (tab := 6) (by simp [tableRows]) row given rfl
  simp only [ClsData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := eq
  exact ⟨x, at_, h1, h2, h3, h4, h5, h6, by rw [← len, h7], h8⟩

/-- A unit read of a class constructor opens the entry at its indices. -/
theorem Recovers.clsCtor_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i n slot nF : F}
    (sent : ((233, [cell r.cur 56, cell r.cur 80, i, n, slot, nF]), (1 : F)) ∈ events) :
    ∃ x y, T.classes[i.val]? = some x ∧ x.ctors[n.val]? = some y ∧ y.slot = slot ∧ y.numFields = nF := by
  have given := provides_of_request batch checked (members := bus233) (by simp [buses]) (by decide) sent
  have entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 7, i, 0, n⟩ :=
    given.entry (tab := 7) (by simp [tableRows])
  obtain ⟨x, at_⟩ := cls_entry tables batch checked h (parent_cls batch checked (.inl rfl) entry)
  obtain ⟨m, len, row⟩ := (tables.classes at_).row
  rw [ofNat_val] at row
  have lt := (cls_children batch checked row n).1.mp entry
  rw [len] at lt
  have ctorAt := List.getElem?_eq_getElem lt
  have ctorRow := (tables.classes at_).ctors ctorAt
  rw [ofNat_val, ofNat_val] at ctorRow
  have eq := provides_unique batch checked (tab := 7) (by simp [tableRows]) ctorRow given rfl
  simp only [ClsCtorData.message, List.cons.injEq, true_and, and_true] at eq
  exact ⟨x, _, at_, ctorAt, eq⟩

private theorem gen_entry (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i n : F}
    (entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 8, i, 0, n⟩) :
    ∃ x y, T.classes[i.val]? = some x ∧ x.gens[n.val]? = some y := by
  obtain ⟨x, at_⟩ := cls_entry tables batch checked h (parent_cls batch checked (.inr rfl) entry)
  obtain ⟨m, len, row⟩ := (tables.classes at_).row
  rw [ofNat_val] at row
  have lt := (cls_children batch checked row n).2.mp entry
  rw [len, ← (tables.classes at_).gens_length] at lt
  exact ⟨x, _, at_, List.getElem?_eq_getElem lt⟩

/-- A unit read of a generated constructor opens the entry at its indices. -/
theorem Recovers.genCtor_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i n slot nF tyD tyN s : F}
    (sent : ((234, [cell r.cur 56, cell r.cur 80, i, n, slot, nF, tyD, tyN, s]), (1 : F)) ∈ events) :
    ∃ x y, T.classes[i.val]? = some x ∧ x.gens[n.val]? = some y ∧ y.slot = slot ∧ y.numFields = nF ∧
      y.tyD = tyD ∧ y.tyN = tyN ∧ y.minor = s := by
  have given := provides_of_request batch checked (members := bus234) (by simp [buses]) (by decide) sent
  obtain ⟨x, y, at_, genAt⟩ := gen_entry tables batch checked h (given.entry (tab := 8) (by simp [tableRows]))
  have row := ((tables.classes at_).gens genAt).row
  rw [ofNat_val, ofNat_val] at row
  have eq := provides_unique batch checked (tab := 8) (by simp [tableRows]) row given rfl
  simp only [GenCtorData.message, List.cons.injEq, true_and, and_true] at eq
  exact ⟨x, y, at_, genAt, eq⟩

/-- A unit read of a field kind opens the entry at its three indices. -/
theorem Recovers.kind_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i n f code target tele : F}
    (sent : ((235, [cell r.cur 56, cell r.cur 80, i, n, f, code, target, tele]), (1 : F)) ∈ events) :
    ∃ x y z, T.classes[i.val]? = some x ∧ x.gens[n.val]? = some y ∧ y.kinds[f.val]? = some z ∧
      z.code = code ∧ z.target = target ∧ z.tele = tele := by
  have given := provides_of_request batch checked (members := bus235) (by simp [buses]) (by decide) sent
  have entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 9, i, n, f⟩ :=
    given.entry (tab := 9) (by simp [tableRows])
  obtain ⟨x, y, at_, genAt⟩ := gen_entry tables batch checked h (parent_gen batch checked rfl entry)
  have gen := (tables.classes at_).gens genAt
  have row := gen.row
  rw [ofNat_val, ofNat_val] at row
  have lt := (gen_kinds batch checked row f).mp entry
  rw [← gen.kinds_length] at lt
  have kindAt := List.getElem?_eq_getElem lt
  have kindRow := gen.kinds kindAt
  rw [ofNat_val, ofNat_val, ofNat_val] at kindRow
  have eq := provides_unique batch checked (tab := 9) (by simp [tableRows]) kindRow given rfl
  simp only [KindData.message, List.cons.injEq, true_and, and_true] at eq
  exact ⟨x, y, _, at_, genAt, kindAt, eq⟩

private theorem tbl_entry (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {t : F}
    (entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 11, 0, 0, t⟩) :
    ∃ x, T.tables[t.val]? = some x := by
  have lt := (root_entries batch checked h t).2.2.1.mp entry
  rw [← tables.tables_length] at lt
  exact ⟨_, List.getElem?_eq_getElem lt⟩

/-- A unit read of a projection table opens the entry at its index. -/
theorem Recovers.tbl_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {t member ctor nFields : F}
    (sent : ((236, [cell r.cur 56, cell r.cur 80, t, member, ctor, nFields]), (1 : F)) ∈ events) :
    ∃ x, T.tables[t.val]? = some x ∧ x.member = member ∧ x.ctor = ctor ∧ x.bodies.length = nFields.val := by
  have given := provides_of_request batch checked (members := bus236) (by simp [buses]) (by decide) sent
  obtain ⟨x, at_⟩ := tbl_entry tables batch checked h (given.entry (tab := 11) (by simp [tableRows]))
  obtain ⟨n, len, row⟩ := (tables.tables at_).row
  rw [ofNat_val] at row
  have eq := provides_unique batch checked (tab := 11) (by simp [tableRows]) row given rfl
  simp only [TblData.message, List.cons.injEq, true_and, and_true] at eq
  exact ⟨x, at_, eq.1, eq.2.1, by rw [← len, eq.2.2]⟩

/-- A unit read of a body opens the entry at its indices. -/
theorem Recovers.body_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {t i body : F}
    (sent : ((237, [cell r.cur 56, cell r.cur 80, t, i, body]), (1 : F)) ∈ events) :
    ∃ x, T.tables[t.val]? = some x ∧ x.bodies[i.val]? = some body := by
  have given := provides_of_request batch checked (members := bus237) (by simp [buses]) (by decide) sent
  have entry : EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 12, t, 0, i⟩ :=
    given.entry (tab := 12) (by simp [tableRows])
  obtain ⟨x, at_⟩ := tbl_entry tables batch checked h (parent_tbl batch checked rfl entry)
  obtain ⟨n, len, row⟩ := (tables.tables at_).row
  rw [ofNat_val] at row
  have lt := (tbl_bodies batch checked row i).mp entry
  rw [len] at lt
  have bodyAt := List.getElem?_eq_getElem lt
  have bodyRow := (tables.tables at_).bodies bodyAt
  rw [ofNat_val, ofNat_val] at bodyRow
  have eq := provides_unique batch checked (tab := 12) (by simp [tableRows]) bodyRow given rfl
  simp only [bodyMessage, List.cons.injEq, true_and, and_true] at eq
  exact ⟨x, at_, eq ▸ bodyAt⟩

/-- A unit read of an auxiliary opens the entry at its index. -/
theorem Recovers.aux_read (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {a m gNP gNctors : F}
    (sent : ((238, [cell r.cur 56, cell r.cur 80, a, m, gNP, gNctors]), (1 : F)) ∈ events) :
    ∃ x, T.auxs[a.val]? = some x ∧ x.container = m ∧ x.numParams = gNP ∧ x.numCtors = gNctors := by
  have given := provides_of_request batch checked (members := bus238) (by simp [buses]) (by decide) sent
  have lt := (root_entries batch checked h a).2.2.2.mp (given.entry (tab := 10) (by simp [tableRows]))
  rw [← tables.auxs_length] at lt
  have at_ := List.getElem?_eq_getElem lt
  have row := tables.auxs at_
  rw [ofNat_val] at row
  have eq := provides_unique batch checked (tab := 10) (by simp [tableRows]) row given rfl
  simp only [AuxData.message, List.cons.injEq, true_and, and_true] at eq
  exact ⟨_, at_, eq⟩

/-! ## Uniqueness -/

private theorem list_eq {α : Type} {P : Nat → α → Prop} {xs ys : List α} (len : xs.length = ys.length)
    (hx : ∀ {i : Nat} {a : α}, xs[i]? = some a → P i a) (hy : ∀ {i : Nat} {a : α}, ys[i]? = some a → P i a)
    (once : ∀ {i a a'}, P i a → P i a' → a = a') : xs = ys := by
  apply List.ext_getElem len
  intro i h h'
  exact once (hx (List.getElem?_eq_getElem h)) (hy (List.getElem?_eq_getElem h'))

private theorem slot_eq (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f : F} {s : Nat} {x y : SlotData} (h : SlotAt key params pvs traces events b f s x)
    (h' : SlotAt key params pvs traces events b f s y) : x = y := by
  obtain ⟨n, len, row⟩ := h.row
  obtain ⟨n', len', row'⟩ := h'.row
  have eq := provides_unique batch checked (tab := 4) (by simp [tableRows]) row row' rfl
  obtain ⟨m, _, _, _, _, _, ihs⟩ := x
  obtain ⟨m', _, _, _, _, _, ihs'⟩ := y
  simp only [SlotData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨code, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
  have : m = m' := by
    cases m <;> cases m' <;> first | rfl | exact absurd (show (_ : F) = _ from code) (by simp [SlotData.code])
  subst this
  congr 1
  refine list_eq (len.symm.trans len') h.ihs h'.ihs ?_
  intro l z z' g g'
  have eq := provides_unique batch checked (tab := 5) (by simp [tableRows]) g g' rfl
  simp only [IhData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨_, _⟩ := z
  obtain ⟨_, _⟩ := z'
  simpa only [IhData.mk.injEq] using eq

private theorem gen_eq (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f : F} {i n : Nat} {x y : GenCtorData} (h : GenCtorAt key params pvs traces events b f i n x)
    (h' : GenCtorAt key params pvs traces events b f i n y) : x = y := by
  have eq := provides_unique batch checked (tab := 8) (by simp [tableRows]) h.row h'.row rfl
  obtain ⟨_, _, _, _, _, ks⟩ := x
  obtain ⟨_, _, _, _, _, ks'⟩ := y
  simp only [GenCtorData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  congr 1
  refine list_eq (h.kinds_length.trans h'.kinds_length.symm) h.kinds h'.kinds ?_
  intro l z z' g g'
  have eq := provides_unique batch checked (tab := 9) (by simp [tableRows]) g g' rfl
  simp only [KindData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨_, _, _⟩ := z
  obtain ⟨_, _, _⟩ := z'
  simpa only [KindData.mk.injEq] using eq

private theorem cls_eq (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f : F} {i : Nat} {x y : ClsData} (h : ClsAt key params pvs traces events b f i x)
    (h' : ClsAt key params pvs traces events b f i y) : x = y := by
  obtain ⟨n, len, row⟩ := h.row
  obtain ⟨n', len', row'⟩ := h'.row
  have eq := provides_unique batch checked (tab := 6) (by simp [tableRows]) row row' rfl
  obtain ⟨_, _, _, _, _, _, _, cs, gs⟩ := x
  obtain ⟨_, _, _, _, _, _, _, cs', gs'⟩ := y
  simp only [ClsData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
  have size : cs.length = cs'.length := len.symm.trans len'
  have ctorsEq : cs = cs' := by
    refine list_eq size h.ctors h'.ctors ?_
    intro l z z' g g'
    have eq := provides_unique batch checked (tab := 7) (by simp [tableRows]) g g' rfl
    simp only [ClsCtorData.message, List.cons.injEq, true_and, and_true] at eq
    obtain ⟨_, _⟩ := z
    obtain ⟨_, _⟩ := z'
    simpa only [ClsCtorData.mk.injEq] using eq
  have gensEq : gs = gs' :=
    list_eq (h.gens_length.trans (size.trans h'.gens_length.symm)) h.gens h'.gens (gen_eq batch checked)
  rw [ctorsEq, gensEq]

private theorem tbl_eq (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {b f : F} {t : Nat} {x y : TblData} (h : TblAt key params pvs traces events b f t x)
    (h' : TblAt key params pvs traces events b f t y) : x = y := by
  obtain ⟨n, len, row⟩ := h.row
  obtain ⟨n', len', row'⟩ := h'.row
  have eq := provides_unique batch checked (tab := 11) (by simp [tableRows]) row row' rfl
  obtain ⟨_, _, _⟩ := x
  obtain ⟨_, _, _⟩ := y
  simp only [TblData.message, List.cons.injEq, true_and, and_true] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  congr 1
  refine list_eq (len.symm.trans len') h.bodies h'.bodies ?_
  intro l z z' g g'
  have eq := provides_unique batch checked (tab := 12) (by simp [tableRows]) g g' rfl
  simpa only [bodyMessage, List.cons.injEq, true_and, and_true] using eq

/-- A header row has one tuple of tables. -/
theorem Recovers.unique {T' : Tables} (left : Recovers key params pvs traces events r T)
    (right : Recovers key params pvs traces events r T')
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true) : T = T' := by
  have h1 := list_eq (left.slots_length.trans right.slots_length.symm) left.slots right.slots
    (slot_eq batch checked)
  have h2 := list_eq (left.classes_length.trans right.classes_length.symm) left.classes right.classes
    (cls_eq batch checked)
  have h3 := list_eq (left.tables_length.trans right.tables_length.symm) left.tables right.tables
    (tbl_eq batch checked)
  have h4 : T.auxs = T'.auxs := by
    refine list_eq (left.auxs_length.trans right.auxs_length.symm) left.auxs right.auxs ?_
    intro a x x' g g'
    have eq := provides_unique batch checked (tab := 10) (by simp [tableRows]) g g' rfl
    simp only [AuxData.message, List.cons.injEq, true_and, and_true] at eq
    obtain ⟨_, _, _⟩ := x
    obtain ⟨_, _, _⟩ := x'
    simpa only [AuxData.mk.injEq] using eq
  obtain ⟨_, _, _, _⟩ := T
  obtain ⟨_, _, _, _⟩ := T'
  simp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end VLean.K.Nested.HeaderRest
