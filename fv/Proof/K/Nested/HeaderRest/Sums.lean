import Proof.K.Nested.HeaderRest.Tables

/-! The running sums of the slot and class tables.

A token of the slot table carries the number of motives and of minor
premises before its index. A token of the class table carries the number of
class constructors before its index. The close row requests both tokens with
the counts of the header, so the header counts are the sizes of these parts
of the recovered tables. -/

set_option autoImplicit false
namespace VLean.K.Nested.HeaderRest
open Swirl Expressions
open LevelNorm (natural)
open Header (hdr ofNat_val)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {j : Nat} {T : Tables}

/-- The numbers of motives and of minor premises among these slots. -/
def motives (xs : List SlotData) : Nat := xs.countP (·.motive)
def minors (xs : List SlotData) : Nat := xs.countP (!·.motive)

/-- The number of constructors of these classes. -/
def ctorCount (xs : List ClsData) : Nat := (xs.map (·.ctors.length)).sum

theorem motives_add_minors (xs : List SlotData) : motives xs + minors xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [motives, minors, List.countP_cons, List.length_cons] at ih ⊢
    cases x.motive <;> simp <;> omega

private theorem take_succ {α : Type} {xs : List α} {n : Nat} {x : α} (at_ : xs[n]? = some x) :
    xs.take (n + 1) = xs.take n ++ [x] := by
  rw [List.take_add_one, at_]
  rfl

private theorem add_val {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) : (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  omega

private theorem index_ne {i : F} {n : Nat} (h : i.val = n + 1) : i ≠ 0 := by
  rintro rfl
  exact absurd h (by simp)

private theorem before_index {i x : F} {n : Nat} (bound : x.val < 2 ^ 28) (here : i = 1 + x) (h : i.val = n + 1) :
    x.val = n := by
  have := Header.succ_val bound
  rw [← here] at this
  omega

/-- A requested slot token carries the counts of the slots before it. -/
theorem slot_sums (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i s1 s2 : F} {s : Header.Site}
    (take : Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 4, 0, 0, i⟩ s1 s2 s) :
    s1.val = motives (T.slots.take i.val) ∧ s2.val = minors (T.slots.take i.val) := by
  induction size : i.val generalizing i s1 s2 s with
  | zero =>
    obtain ⟨s', give⟩ := Header.provided_of_requested batch (chain_single batch checked) (by decide) take
    have zero : i = 0 := Fin.ext size
    cases Provided.origin give batch checked (by simp [tabs]) with
    | root t r' _ _ _ _ sums => exact ⟨by rw [sums.1]; rfl, by rw [sums.2]; rfl⟩
    | child t r' _ _ _ _ sums => exact ⟨by rw [sums.1]; rfl, by rw [sums.2]; rfl⟩
    | next e r' mem _ row coord _ =>
      have := Header.succ_val (index_bound batch checked mem row)
      rw [← show i = 1 + cell r'.cur e.index from congrArg Coord.index coord, zero] at this
      exact absurd this (by simp)
  | succ n ih =>
    obtain ⟨s', give⟩ := Header.provided_of_requested batch (chain_single batch checked) (by decide) take
    have nonzero := index_ne size
    cases Provided.origin give batch checked (by simp [tabs]) with
    | root t r' _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | child t r' _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | next e r' mem _ row coord sums =>
      have own := entry_takes (params := params) checked mem row
      have known : e = slotMotiveEntry ∨ e = slotMinorEntry :=
        (by decide : ∀ e ∈ entries, e.tab = 4 → e = slotMotiveEntry ∨ e = slotMinorEntry) e mem
          (congrArg Coord.tab coord).symm
      have bound := index_bound batch checked mem row
      simp only [Entry.coord, Coord.mk.injEq] at coord
      obtain ⟨block, first, tab, p1, p2, here⟩ := coord
      simp only [Entry.coord, ← block, ← first, ← tab, ← p1, ← p2] at own
      have val := before_index bound here size
      have old := ih own val
      rcases known with rfl | rfl
      · have live := (row.row batch checked (m := slotMotive) (by simp [rows]) ⟨rfl, rfl⟩)
        have given : Provides key params pvs traces events bus230
            (SlotData.message ⟨true, _, _, _, _, _, []⟩ _ _ _ _) :=
          ⟨slotMotive, by simp [bus230], _, _, live, rfl⟩
        have at_ := given.entry (tab := 4) (by simp [tableRows])
        have lt := (root_entries batch checked h _).1.mp
          (show EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 4, 0, 0, cell r'.cur 195⟩ from
            block ▸ first ▸ at_)
        rw [← tables.slots_length] at lt
        have found := List.getElem?_eq_getElem lt
        obtain ⟨count, _, slotRow⟩ := (tables.slots found).row
        rw [ofNat_val] at slotRow
        have eq := provides_unique batch checked (tab := 4) (by simp [tableRows]) slotRow given
          (by simp only [block, first]; rfl)
        simp only [SlotData.message, SlotData.code, List.cons.injEq] at eq
        have motive : (T.slots[(cell r'.cur 195).val]).motive = true := by
          by_contra no
          rw [Bool.not_eq_true] at no
          simp [no] at eq
        change (cell r'.cur 195).val = n at val
        simp only [val] at motive found
        have b1 := live.active.natBound (col := 56) (by decide)
        rw [take_succ found, sums.1, sums.2]
        change (cell r'.cur 56).val = _ ∧ (cell r'.cur 59).val = _ at old
        change (1 + cell r'.cur 56).val = _ ∧ (cell r'.cur 59).val = _
        rw [Header.succ_val b1, old.1, old.2]
        simp only [motives, minors, List.countP_append, List.countP_singleton, motive, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_true, ite_false, Nat.add_zero, and_self]
      · have live := (row.row batch checked (m := slotMinor) (by simp [rows]) ⟨rfl, rfl⟩)
        have given : Provides key params pvs traces events bus230
            (SlotData.message ⟨false, _, _, _, _, _, []⟩ _ _ _ _) :=
          ⟨slotMinor, by simp [bus230], _, _, live, rfl⟩
        have at_ := given.entry (tab := 4) (by simp [tableRows])
        have lt := (root_entries batch checked h _).1.mp
          (show EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 4, 0, 0, cell r'.cur 198⟩ from
            block ▸ first ▸ at_)
        rw [← tables.slots_length] at lt
        have found := List.getElem?_eq_getElem lt
        obtain ⟨count, _, slotRow⟩ := (tables.slots found).row
        rw [ofNat_val] at slotRow
        have eq := provides_unique batch checked (tab := 4) (by simp [tableRows]) slotRow given
          (by simp only [block, first]; rfl)
        simp only [SlotData.message, SlotData.code, List.cons.injEq] at eq
        have motive : (T.slots[(cell r'.cur 198).val]).motive = false := by
          by_contra no
          rw [Bool.not_eq_false] at no
          simp [no] at eq
        change (cell r'.cur 198).val = n at val
        simp only [val] at motive found
        have b2 := live.active.natBound (col := 59) (by decide)
        rw [take_succ found, sums.1, sums.2]
        change (cell r'.cur 56).val = _ ∧ (cell r'.cur 59).val = _ at old
        change (cell r'.cur 56).val = _ ∧ (1 + cell r'.cur 59).val = _
        rw [Header.succ_val b2, old.1, old.2]
        simp only [motives, minors, List.countP_append, List.countP_singleton, motive, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_true, ite_false, Nat.add_zero, and_self]

/-- A requested class token carries the number of constructors before it. -/
theorem cls_sums (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {i s1 s2 : F} {s : Header.Site}
    (take : Taken key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 6, 0, 0, i⟩ s1 s2 s) :
    s1.val = ctorCount (T.classes.take i.val) := by
  induction size : i.val generalizing i s1 s2 s with
  | zero =>
    obtain ⟨s', give⟩ := Header.provided_of_requested batch (chain_single batch checked) (by decide) take
    have zero : i = 0 := Fin.ext size
    cases Provided.origin give batch checked (by simp [tabs]) with
    | root t r' _ _ _ _ sums => rw [sums.1]; rfl
    | child t r' _ _ _ _ sums => rw [sums.1]; rfl
    | next e r' mem _ row coord _ =>
      have := Header.succ_val (index_bound batch checked mem row)
      rw [← show i = 1 + cell r'.cur e.index from congrArg Coord.index coord, zero] at this
      exact absurd this (by simp)
  | succ n ih =>
    obtain ⟨s', give⟩ := Header.provided_of_requested batch (chain_single batch checked) (by decide) take
    have nonzero := index_ne size
    cases Provided.origin give batch checked (by simp [tabs]) with
    | root t r' _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | child t r' _ _ _ coord _ => exact absurd (congrArg Coord.index coord) nonzero
    | next e r' mem _ row coord sums =>
      have own := entry_takes (params := params) checked mem row
      have known : e = clsEntry := (by decide : ∀ e ∈ entries, e.tab = 6 → e = clsEntry) e mem
        (congrArg Coord.tab coord).symm
      have bound := index_bound batch checked mem row
      simp only [Entry.coord, Coord.mk.injEq] at coord
      obtain ⟨block, first, tab, p1, p2, here⟩ := coord
      simp only [Entry.coord, ← block, ← first, ← tab, ← p1, ← p2] at own
      have val := before_index bound here size
      have old := ih own val
      subst known
      have live := (row.row batch checked (m := cls) (by simp [rows]) ⟨rfl, rfl⟩)
      have given : Provides key params pvs traces events bus232
          (ClsData.message ⟨_, _, _, _, _, _, _, [], []⟩ _ _ _ _) :=
        ⟨cls, by simp [bus232], _, _, live, rfl⟩
      have at_ := given.entry (tab := 6) (by simp [tableRows])
      have lt := (root_entries batch checked h _).2.1.mp
        (show EntryAt key params pvs traces ⟨cell r.cur 56, cell r.cur 80, 6, 0, 0, cell r'.cur 66⟩ from
          block ▸ first ▸ at_)
      rw [← tables.classes_length] at lt
      have found := List.getElem?_eq_getElem lt
      obtain ⟨count, len, clsRow⟩ := (tables.classes found).row
      rw [ofNat_val] at clsRow
      have eq := provides_unique batch checked (tab := 6) (by simp [tableRows]) clsRow given
        (by simp only [block, first]; rfl)
      simp only [ClsData.message, List.cons.injEq] at eq
      have same : count = cell r'.cur 136 := eq.2.2.2.2.2.2.2.2.2.1
      rw [same] at len
      change (cell r'.cur 66).val = n at val
      simp only [val] at len found
      have b1 := live.active.natBound (col := 56) (by decide)
      have b2 := live.active.natBound (col := 136) (by decide)
      rw [take_succ found, sums.1]
      change (cell r'.cur 56 + cell r'.cur 136).val = _
      rw [add_val b1 b2, len]
      change (cell r'.cur 56).val = _ at old
      simp only [ctorCount, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at old ⊢
      rw [old]

/-- The header counts classes, minor premises and class constructors: the
slots have one motive for each class, and one minor premise for each class
constructor. -/
theorem header_sums (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) :
    motives T.slots = (cell r.cur 115).val ∧ minors T.slots = (cell r.cur 118).val ∧
      ctorCount T.classes = (cell r.cur 118).val := by
  obtain ⟨_, slots, classes, _⟩ := root_stops batch checked h
  have s := slot_sums tables batch checked h slots
  have t := cls_sums tables batch checked h classes
  rw [← tables.slots_length, List.take_length] at s
  rw [← tables.classes_length, List.take_length] at t
  exact ⟨s.1.symm, s.2.symm, t.symm⟩

theorem slots_count (tables : Recovers key params pvs traces events r T)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) :
    motives T.slots = T.classes.length ∧ minors T.slots = ctorCount T.classes ∧
      T.slots.length = T.classes.length + ctorCount T.classes := by
  obtain ⟨a, b, c⟩ := header_sums tables batch checked h
  have sum := motives_add_minors T.slots
  have classes := tables.classes_length
  omega

end VLean.K.Nested.HeaderRest
