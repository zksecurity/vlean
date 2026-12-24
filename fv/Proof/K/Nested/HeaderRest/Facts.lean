import Proof.K.Nested.HeaderRest.Sums
import Proof.K.Nested.Substitution.Comparison
import Proof.K.Nested.Substitution.Simplify
import Proof.K.Nested.Leq
import Proof.K.Nested.ArrayOps.Take
import Proof.K.Spine

/-! What the rows of the remaining header tables check about their entries.

A table entry is a list of columns. Its row also compares these columns with
the header, with the member and recursor tables, and with the declaration
stores. The structures below collect the results for one entry. A column
without a clause here has no check in its row: the ordinary classes, the
field kinds, the fields of the induction hypotheses and the minor slot of a
generated constructor are compared by the class and generator families. -/

set_option autoImplicit false
namespace VLean.K.Nested.HeaderRest
open Swirl Expressions
open LevelNorm (Member need natural eq on)
open Judgment.Normal (Active record)
open Judgment.Application (Store)
open Header (hdr ofNat_val val_ofNat splitAt SlotRead)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {T : Tables} {H : Header.Tables}

private theorem add_val {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) : (x + y).val = x.val + y.val := by
  rw [Fin.val_add]
  omega

private theorem index_lt {α : Type} {l : List α} {i : Nat} {x : α} (at_ : l[i]? = some x) {n : F}
    (len : l.length = n.val) : (ofNat i).val = i :=
  val_ofNat (len ▸ (List.getElem?_eq_some_iff.mp at_).1)

private theorem get_index {xs : List VLean.Expr} {i : Nat} {e : VLean.Expr} (h : Core.Get xs i e) :
    xs[i]? = some e := by
  induction h with
  | get_last p x i len =>
    have : i = p.length := by simpa using len.symm
    subst this
    simp
  | get_prev p x tail i before _ ih =>
    rw [List.getElem?_append_left (by simpa using before)]
    exact ih

private theorem array_length (store : Store key params pvs heights traces events d)
    {m : Member} (live : Active params events m r) {start : Nat} (mem : record m.selector 5 start 7 ∈ m.reads) :
    (Arrays.readArray d traces (cell r.cur start)).length = (cell r.cur (start+4)).val := by
  have view := Arrays.view (b := .expr) (id := cell r.cur start) (len := cell r.cur (start+4))
    store.batch store.arrays (live.record mem)
  simpa [Arrays.readArray] using view.length

private theorem levels_length (store : Store key params pvs heights traces events d)
    {m : Member} (live : Active params events m r) {start : Nat} (mem : record m.selector 6 start 6 ∈ m.reads) :
    (Arrays.readLevels traces (cell r.cur start)).length = (cell r.cur (start+4)).val := by
  have view := Arrays.view (b := .level) (id := cell r.cur start) (len := cell r.cur (start+4))
    store.batch store.arrays (live.record mem)
  simpa [Arrays.readLevels] using view.length

private theorem level_zero (store : Store key params pvs heights traces events d)
    (level : Levels.checkAir key = true) {m : Member} (live : Active params events m r) {start : Nat}
    (mem : record m.selector 4 start 7 ∈ m.reads) (tag : on m.selector (c (start+1)) ∈ m.zeros) :
    Levels.read traces (cell r.cur start) = .zero :=
  (LevelMax.record store.batch level (live.record mem)).shape.isZero (live.poly tag)

/-! ## The generator header -/

/-- The header row as the provider of `NpGenHdr`. -/
theorem genHdr_row (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) : Row key params pvs traces events genHdr j r :=
  (of_header h).row batch checked (by simp [rows]) ⟨rfl, rfl⟩

/-- A unit read of the generator header returns the two arrays of the header
row. The rank alone selects the row. -/
theorem genHdr_read (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) {b f pre pvars : F}
    (sent : ((224, [b, f, pre, pvars]), (1 : F)) ∈ events) (first : f = cell r.cur 80) :
    b = cell r.cur 56 ∧ pre = cell r.cur 153 ∧ pvars = cell r.cur 160 := by
  obtain ⟨m, among, j', r', row, msg⟩ :=
    provides_of_request batch checked (members := bus224) (by simp [buses]) (by decide) sent
  simp only [bus224, List.mem_singleton] at among
  subst among
  simp only [genHdr, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
  have other := Selected.header (row.selected) batch checked
  have same := Header.hdr_unique batch (base_check checked) other h first
  subst same
  cases other.frame_eq h
  exact ⟨rfl, rfl, rfl⟩

/-- The checks of the header row on the generator arrays and level arrays. -/
structure GenHdrFacts (d : Decoders) (traces : List (Option Trace)) (r : Frame) : Prop where
  pre_length : (Arrays.readArray d traces (cell r.cur 153)).length = (cell r.cur 121).val + (cell r.cur 130).val
  pvars_length : (Arrays.readArray d traces (cell r.cur 160)).length = (cell r.cur 121).val + (cell r.cur 130).val
  params_length : (Arrays.readArray d traces (cell r.cur 139)).length = (cell r.cur 121).val
  /-- The prefix variables start with the parameters. -/
  params : Arrays.readArray d traces (cell r.cur 139) =
    (Arrays.readArray d traces (cell r.cur 160)).take (cell r.cur 121).val
  idLevels_length : (Arrays.readLevels traces (cell r.cur 90)).length = (cell r.cur 136).val
  shLevels_length : (Arrays.readLevels traces (cell r.cur 189)).length = (cell r.cur 136).val
  recLevels_length : (Arrays.readLevels traces (cell r.cur 170)).length = (cell r.cur 102).val + (cell r.cur 136).val

theorem genHdr_facts (store : Store key params pvs heights traces events d) (checked : checkInventory key = true)
    (take : ArrayOps.checkTake key = true) (concat : Judgment.Stuck.checkConcat key = true)
    (h : Header.Row key params pvs traces events hdr j r) : GenHdrFacts d traces r := by
  have live := (genHdr_row store.batch checked h).active
  have nP := live.natBound (col := 121) (by decide)
  have nS := live.natBound (col := 130) (by decide)
  have nu := live.natBound (col := 136) (by decide)
  have large := live.natBound (col := 102) (by decide)
  have pre := live.column (col := 157) (rhs := c 121 +ₑ c 130) (by decide)
  have pvars := live.column (col := 164) (rhs := c 121 +ₑ c 130) (by decide)
  have ps := live.column (col := 143) (rhs := c 121) (by decide)
  have idLv := live.column (col := 94) (rhs := c 136) (by decide)
  have shLv := live.column (col := 193) (rhs := c 136) (by decide)
  have recLv := live.column (col := 174) (rhs := c 102 +ₑ c 136) (by decide)
  simp only [total] at pre pvars ps idLv shLv recLv
  have taken := ArrayOps.takeReads store take concat
    (live.request (bus := 197) (message := [c 160, c 121, c 139]) (by decide))
  exact {
    pre_length := by rw [array_length store live (start := 153) (by decide), pre, add_val nP nS]
    pvars_length := by rw [array_length store live (start := 160) (by decide), pvars, add_val nP nS]
    params_length := by rw [array_length store live (start := 139) (by decide), ps]
    params := taken
    idLevels_length := by rw [levels_length store live (start := 90) (by decide), idLv]
    shLevels_length := by rw [levels_length store live (start := 189) (by decide), shLv]
    recLevels_length := by rw [levels_length store live (start := 170) (by decide), recLv, add_val large nu] }

/-- The providers of the level comparison. -/
structure LevelChecks (key : OracleCircuit) : Prop where
  levels : K.Levels.checkAir key = true
  levelNeq : Nested.Levels.checkClNeq key = true
  combining : Substitution.checkComb key = true
  simplify : Substitution.checkSimp key = true
  leq : Leq.checkClLeq key = true
  leqTop : Substitution.checkLeqTop key = true
  equiv : Substitution.checkEquiv key = true
  byCases : Substitution.checkByCases key = true
  substOne : Substitution.checkSubst1 key = true

/-- The flag `isProp` of the header is the level test of the certificate. -/
theorem isProp_iff (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (checks : LevelChecks key) (h : Header.Row key params pvs traces events hdr j r) :
    cell r.cur 96 = 1 ↔ (Substitution.namedLevel (K.Levels.read traces (cell r.cur 195))).isEquiv .zero = some true := by
  have live := (genHdr_row batch checked h).active
  have flag := live.column (col := 96) (rhs := c 220) (by decide)
  have off := live.poly (e := (k (-2) +ₑ c 77) *ₑ c 220) (by decide)
  have inverse := live.poly (e := .sub ((k (-2) +ₑ c 77) *ₑ c 221) (k 1 +ₑ (c 220 *ₑ k (-1)))) (by decide)
  simp only [total] at flag off inverse
  have zero : K.Levels.read traces (cell r.cur 209) = .zero :=
    (LevelMax.record batch checks.levels (live.record (bus := 4) (start := 209) (width := 7) (by decide))).shape.isZero
      (live.poly (e := c 210) (by decide))
  have code := Substitution.clEq_of_request batch checks.levels checks.levelNeq checks.leqTop checks.equiv
    (Substitution.clSimp_of_request batch checks.levels checks.combining checks.simplify)
    (Leq.readsClLeq batch checks.levels checks.levelNeq checks.substOne checks.byCases checks.combining
      checks.simplify checks.leq)
    (live.request (bus := 214) (message := [c 195, c 209, c 77]) (by decide))
  simp only [total, zero] at code
  rw [flag]
  constructor
  · intro one
    refine Substitution.code_eq_two (code.trans ?_)
    rw [one] at off
    grind
  · intro same
    change Substitution.levelResultCode (Substitution.namedLevel _ |>.isEquiv .zero) = _ at code
    rw [same] at code
    change (2 : F) = _ at code
    rw [← code] at inverse
    grind

/-! ## Slots -/

structure SlotFacts (d : Decoders) (traces : List (Option Trace)) (r : Frame) (T : Tables)
    (s : Nat) (x : SlotData) : Prop where
  /-- The prefix variable of the slot is `fvar (nP + s) (sort zero)`. -/
  variable_ : (Arrays.readArray d traces (cell r.cur 160))[(cell r.cur 121).val + s]? =
    some (.fvar ((cell r.cur 121).val + s) (.sort .zero))
  /-- A motive has its former in the constructor column, and its class is
  the number of motives before it. -/
  motive : x.motive = true → x.ctor = x.ind ∧ x.cls.val = motives (T.slots.take s) ∧
    x.cls.val < T.classes.length ∧ x.ihs = []
  /-- A minor premise has its constructor in the former column, and has no
  levels and no parameters. -/
  minor : x.motive = false → x.ind = x.ctor ∧ Arrays.readLevels traces x.lvls = [] ∧
    Arrays.readArray d traces x.ds = []

/-- The variable at a slot row. -/
private theorem slot_variable (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (level : Levels.checkAir key = true)
    (reader : d.readLevel = Levels.read traces)
    {m : Member} {r' : Frame} (live : Active params events m r') {pv np s v ty lv : Nat}
    (sent : need m.selector 8 [c pv, c np +ₑ c s, c v] ∈ m.reads)
    (var : record m.selector 3 v 9 ∈ m.reads) (sort : record m.selector 3 ty 9 ∈ m.reads)
    (zero : record m.selector 4 lv 7 ∈ m.reads)
    (tag : eq m.selector (v+1) (k 1) ∈ m.zeros) (index : eq m.selector (v+2) (c np +ₑ c s) ∈ m.zeros)
    (type : eq m.selector (v+3) (c ty) ∈ m.zeros) (sortTag : eq m.selector (ty+1) (k 2) ∈ m.zeros)
    (sortLevel : eq m.selector (ty+2) (c lv) ∈ m.zeros) (zeroTag : on m.selector (c (lv+1)) ∈ m.zeros)
    (npB : natural m.selector np ∈ m.splits) (sB : natural m.selector s ∈ m.splits) :
    (Arrays.readArray d traces (cell r'.cur pv))[(cell r'.cur np).val + (cell r'.cur s).val]? =
      some (.fvar ((cell r'.cur np).val + (cell r'.cur s).val) (.sort .zero)) := by
  have sum : (cell r'.cur np + cell r'.cur s).val = (cell r'.cur np).val + (cell r'.cur s).val :=
    add_val (live.natBound npB) (live.natBound sB)
  have at_ := get_index (Arrays.get store.batch store.arrays get (live.request sent) (readExpr d traces))
  simp only [total, sum] at at_
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live var
  obtain ⟨row', value', ht', hx', _⟩ := Apps.expr_at store live sort
  have sortAt : readExpr d traces (cell r'.cur ty) = .sort .zero := by
    rw [value']
    simp only [construct, ht', hx', live.column sortTag, live.column sortLevel, total, reader,
      level_zero store level live zero zeroTag]
    rfl
  have varAt : readExpr d traces (cell r'.cur v) =
      .fvar ((cell r'.cur np).val + (cell r'.cur s).val) (.sort .zero) := by
    rw [value]
    simp only [construct, ht, hx, hy, live.column tag, live.column index, live.column type, total, sum, ← sortAt]
    rfl
  rw [← varAt]
  exact at_

/-- Every slot has its prefix variable, and the pins of its kind. -/
theorem slot_facts (store : Store key params pvs heights traces events d) (checked : checkInventory key = true)
    (get : Arrays.checkGet key = true) (level : Levels.checkAir key = true)
    (reader : d.readLevel = Levels.read traces) (h : Header.Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) {s : Nat} {x : SlotData}
    (at_ : T.slots[s]? = some x) : SlotFacts d traces r T s x := by
  have indexVal := index_lt at_ tables.slots_length
  obtain ⟨count, len, m, among, j', r', row, msg⟩ := (tables.slots at_).row
  simp only [bus230, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [slotMotive, Header.member, SlotData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨block, first, index, code, ind, _, _, cls, ctor, zero⟩ := msg
    have live := row.active
    have scalar := Header.header_read store.batch (base_check checked) h (live.request (bus := 222)
      (message := [c 62, c 103, c 186, c 169, c 154, c 136, c 133, c 157, c 145, c 163, c 148, c 151, c 160,
        c 166, c 189, c 198, c 130, c 192]) (by decide)) first
    simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    have nP : cell r'.cur 154 = cell r.cur 121 := scalar.2.2.2.2.1
    have arrays := (genHdr_read store.batch checked h (live.request (bus := 224)
      (message := [c 62, c 103, c 172, c 179]) (by decide)) first).2.2
    simp only [total] at arrays
    have var := slot_variable store get level reader live (pv := 179) (np := 154) (s := 195) (v := 205)
      (ty := 221) (lv := 214) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [arrays, nP, index, indexVal] at var
    have motive : x.motive = true := by
      by_contra no
      rw [Bool.not_eq_true] at no
      simp [SlotData.code, no] at code
    have own := entry_takes (params := params) checked (e := slotMotiveEntry) (by simp [entries]) row.selected
    have before := (slot_sums tables store.batch checked h (i := cell r'.cur 195) (by
      rw [← block, ← first]
      exact own)).1
    change (cell r'.cur 56).val = _ at before
    rw [index, indexVal, ← show cell r'.cur 69 = cell r'.cur 56 from live.column (rhs := c 56) (by decide),
      cls] at before
    refine ⟨var, fun _ => ⟨?_, before, ?_, ?_⟩, fun no => ?_⟩
    · rw [← ctor, ← ind]
      exact live.column (rhs := c 106) (by decide)
    · rw [before, ← (slots_count tables store.batch checked h).1]
      have le : motives (T.slots.take (s + 1)) ≤ motives T.slots :=
        (List.take_sublist _ _).countP_le
      rw [List.take_add_one, at_] at le
      simp only [motives, Option.toList_some, List.countP_append, List.countP_singleton, motive, ite_true] at le ⊢
      omega
    · exact List.length_eq_zero_iff.mp (by rw [← len, ← zero]; rfl)
    · rw [motive] at no
      exact absurd no (by decide)
  · simp only [slotMinor, Header.member, SlotData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨block, first, index, code, ind, lvls, ds, _, ctor, _⟩ := msg
    have live := row.active
    have scalar := Header.header_read store.batch (base_check checked) h (live.request (bus := 222)
      (message := [c 62, c 103, c 189, c 172, c 157, c 136, c 133, c 160, c 145, c 166, c 148, c 154, c 163,
        c 169, c 192, c 201, c 130, c 195]) (by decide)) first
    simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    have nP : cell r'.cur 157 = cell r.cur 121 := scalar.2.2.2.2.1
    have arrays := (genHdr_read store.batch checked h (live.request (bus := 224)
      (message := [c 62, c 103, c 175, c 182]) (by decide)) first).2.2
    simp only [total] at arrays
    have var := slot_variable store get level reader live (pv := 182) (np := 157) (s := 198) (v := 208)
      (ty := 224) (lv := 217) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [arrays, nP, index, indexVal] at var
    refine ⟨var, fun yes => ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
    · simp [SlotData.code, yes] at code
    · rw [← ctor, ← ind]
      exact live.column (rhs := c 72) (by decide)
    · rw [← lvls]
      exact List.length_eq_zero_iff.mp ((levels_length store live (start := 139) (by decide)).trans
        (congrArg Fin.val (live.poly (e := c 143) (by decide))))
    · rw [← ds]
      exact List.length_eq_zero_iff.mp ((array_length store live (start := 96) (by decide)).trans
        (congrArg Fin.val (live.poly (e := c 100) (by decide))))

/-- The prefix variables after the parameters are the variables of the slots. -/
theorem slot_variables (store : Store key params pvs heights traces events d) (checked : checkInventory key = true)
    (get : Arrays.checkGet key = true) (level : Levels.checkAir key = true)
    (take : ArrayOps.checkTake key = true) (concat : Judgment.Stuck.checkConcat key = true)
    (reader : d.readLevel = Levels.read traces) (h : Header.Row key params pvs traces events hdr j r) :
    Arrays.readArray d traces (cell r.cur 160) = Arrays.readArray d traces (cell r.cur 139) ++
      (List.range (cell r.cur 130).val).map fun s => .fvar ((cell r.cur 121).val + s) (.sort .zero) := by
  obtain ⟨T, tables⟩ := tables_of_header store.batch checked h
  have facts := genHdr_facts store checked take concat h
  rw [facts.params]
  conv => lhs; rw [← List.take_append_drop (cell r.cur 121).val (Arrays.readArray d traces (cell r.cur 160))]
  congr 1
  apply List.ext_getElem?
  intro s
  rw [List.getElem?_drop, List.getElem?_map]
  by_cases lt : s < (cell r.cur 130).val
  · rw [List.getElem?_range lt]
    exact (slot_facts store checked get level reader h tables
      (List.getElem?_eq_getElem (tables.slots_length ▸ lt))).variable_
  · rw [List.getElem?_eq_none (by rw [facts.pvars_length]; omega),
      List.getElem?_eq_none (by simpa using lt)]
    rfl

/-! ## Classes -/

structure ClsFacts (r : Frame) (x : ClsData) : Prop where
  /-- The member code is 0 outside the block, and at most the number of
  members. -/
  member : x.member.val ≤ (cell r.cur 99).val
  /-- The two constructor tables list the same constructors. -/
  constructors : x.gens.map (fun y => (y.slot, y.numFields)) = x.ctors.map fun y => (y.slot, y.numFields)
  kinds : ∀ y ∈ x.gens, y.kinds.length = y.numFields.val

theorem cls_facts (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
    {i : Nat} {x : ClsData} (at_ : T.classes[i]? = some x) : ClsFacts r x := by
  have indexVal := index_lt at_ tables.classes_length
  have entry := tables.classes at_
  refine ⟨?_, ?_, fun y mem => ?_⟩
  · obtain ⟨count, _, m, among, j', r', row, msg⟩ := entry.row
    simp only [bus232, List.mem_singleton] at among
    subst among
    simp only [cls, Header.member, ClsData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨_, first, _, _, _, _, _, _, member, _⟩ := msg
    have live := row.active
    have scalar := Header.header_read batch (base_check checked) h (live.request (bus := 222)
      (message := [c 59, c 76, c 166, c 163, c 145, c 118, c 115, c 151, c 130, c 157, c 133, c 142, c 154,
        c 160, c 169, c 175, c 112, c 172]) (by decide)) first
    simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    have size : cell r'.cur 115 = cell r.cur 99 := scalar.2.2.2.2.2.2.1
    have diff := live.bound (s := splitAt 11 (c 115 +ₑ (c 127 *ₑ k (-1))) 182) (by decide) live.live
    have le := le28 (right := cell r'.cur 115) (live.natBound (col := 127) (by decide)) diff
      (by simp only [splitAt, total]; grind)
    rwa [member, size] at le
  · apply List.ext_getElem?
    intro n
    rw [List.getElem?_map, List.getElem?_map]
    rcases Nat.lt_or_ge n x.ctors.length with lt | ge
    · have genAt := List.getElem?_eq_getElem (entry.gens_length ▸ lt : n < x.gens.length)
      have ctorAt := List.getElem?_eq_getElem lt
      obtain ⟨count, len, _⟩ := entry.row
      have ordinalVal := index_lt ctorAt len.symm
      obtain ⟨m, among, j', r', row, msg⟩ := (entry.gens genAt).row
      simp only [bus234, List.mem_singleton] at among
      subst among
      simp only [genCtor, Header.member, GenCtorData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at msg
      obtain ⟨block, first, index, ordinal, slot, nF, _⟩ := msg
      have sent := row.active.request (bus := 233) (message := [c 56, c 66, c 63, c 69, c 78, c 72]) (by decide)
      simp only [List.map_cons, List.map_nil, total, block, first, index, ordinal, slot, nF] at sent
      obtain ⟨x', y, at', ctorAt', eqs⟩ := tables.clsCtor_read batch checked h sent
      rw [indexVal, at_] at at'
      cases at'
      rw [ordinalVal, ctorAt] at ctorAt'
      cases ctorAt'
      rw [genAt, ctorAt]
      simp only [Option.map_some, eqs.1, eqs.2]
    · rw [List.getElem?_eq_none ge, List.getElem?_eq_none (entry.gens_length ▸ ge)]
      rfl
  · obtain ⟨n, genAt⟩ := List.mem_iff_getElem?.mp mem
    exact (entry.gens genAt).kinds_length

/-! ## Auxiliaries -/

/-- An auxiliary with the entry `k + a` of the recursor table. -/
structure AuxFacts (events : List Event) (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (H : Header.Tables) (a : Nat) (x : AuxData) : Prop where
  /-- The recursor has one rule for each container constructor, in order. -/
  recursor : ∃ y, H.recs[(cell r.cur 99).val + a]? = some y ∧ y.rules.length = x.numCtors.val ∧
    (∀ {n : Nat} {z : Header.RuleData}, y.rules[n]? = some z →
      ((86, [z.ctor, x.container, ofNat n]), (1 : F)) ∈ events ∧
      ∃ q, ((85, [z.ctor, x.numParams, z.numFields, q]), (1 : F)) ∈ events ∧
        (q.val < 2 ^ 28 → q.val < (cell r.cur 80).val)) ∧
    /- The major premise of the recursor type is an application of the container. -/
    ∃ e dom body head args us, ((105, [y.type, cell r.cur 176 + y.numIndices, e]), (1 : F)) ∈ events ∧
      readExpr d traces e = .pi (readExpr d traces dom) body ∧ ((15, [dom, head, args]), (1 : F)) ∈ events ∧
      readExpr d traces head = .const (d.slot x.container) us
  /-- The container is not a member of the block. -/
  outside : ((46, [x.container, cell r.cur 56, 0]), (1 : F)) ∈ events
  data : ∃ nIdx rec q, ((84, [x.container, x.numParams, nIdx, x.numCtors, rec, q]), (1 : F)) ∈ events ∧
    (q.val < 2 ^ 28 → q.val < (cell r.cur 80).val)

private theorem rank_lt {first q x : F} (bound : first.val < 2 ^ 28) (small : q.val < 2 ^ 28)
    (diff : x.val < 2 ^ 28) (same : x = (-1 + first) + q * (-1)) : q.val < first.val := by
  have sum : (1 + q) + x = first := by grind
  have val := congrArg Fin.val sum
  have one := Header.succ_val small
  rw [Fin.val_add, one] at val
  omega

theorem aux_facts (store : Store key params pvs heights traces events d) (checked : checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r) (base : Header.Recovers key params pvs traces events r H)
    (tables : Recovers key params pvs traces events r T) {a : Nat} {x : AuxData}
    (at_ : T.auxs[a]? = some x) : AuxFacts events d traces r H a x := by
  have indexVal := index_lt at_ tables.auxs_length
  obtain ⟨m, among, j', r', row, msg⟩ := tables.auxs at_
  simp only [bus238, List.mem_singleton] at among
  subst among
  simp only [aux, Header.member, AuxData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
    and_true] at msg
  obtain ⟨block, first, index, container, numParams, numCtors⟩ := msg
  have live := row.active
  have scalar := Header.header_read store.batch (base_check checked) h (live.request (bus := 222)
    (message := [c 66, c 94, c 193, c 190, c 172, c 133, c 130, c 175, c 160, c 184, c 163, c 169, c 181,
      c 187, c 196, c 226, c 127, c 199]) (by decide)) first
  simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
  have size : cell r'.cur 130 = cell r.cur 99 := scalar.2.2.2.2.2.2.1
  have prefix_ : cell r'.cur 196 = cell r.cur 176 := scalar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have firstBound := live.natBound (col := 94) (by decide)
  have position : (cell r'.cur 56 + cell r'.cur 130).val = (cell r.cur 99).val + a := by
    rw [add_val (live.natBound (col := 56) (by decide)) (live.natBound (col := 130) (by decide)), index, size,
      indexVal, Nat.add_comm]
  have recRead := live.request (bus := 228)
    (message := [c 66, c 94, c 56 +ₑ c 130, c 202, c 166, c 242, c 178, c 245, c 82, c 109]) (by decide)
  simp only [List.map_cons, List.map_nil, total, block, first] at recRead
  obtain ⟨y, recAt, _, nIdx, _, rules, type, _⟩ := base.rec_read store.batch (base_check checked) h recRead
  rw [position] at recAt
  have count : cell r'.cur 178 = cell r'.cur 97 := live.column (rhs := c 97) (by decide)
  refine ⟨⟨y, recAt, by rw [rules, count, numCtors], ?_, ?_⟩, ?_, ?_⟩
  · -- Rule `n` is the entry `n` of table 13 of the auxiliary.
    intro n z ruleAt
    have small : n < (cell r'.cur 178).val := rules ▸ (List.getElem?_eq_some_iff.mp ruleAt).1
    have ordinalVal : (ofNat n).val = n := val_ofNat small
    obtain ⟨e, mem, j₂, r₂, row₂, coord⟩ := (child_entries (params := params) store.batch checked (t := auxRules)
      (by simp [children]) row.selected (ofNat n)).mpr (by rw [ordinalVal]; exact small)
    have known : e = auxRuleEntry := (by decide : ∀ e ∈ entries, e.tab = 13 → e = auxRuleEntry) e mem
      (congrArg Coord.tab coord)
    subst known
    change (⟨cell r₂.cur 59, cell r₂.cur 90, 13, cell r₂.cur 56, 0, cell r₂.cur 111⟩ : Coord) =
      ⟨cell r'.cur 66, cell r'.cur 94, 13, cell r'.cur 56, 0, ofNat n⟩ at coord
    simp only [Coord.mk.injEq, true_and] at coord
    obtain ⟨block₂, first₂, index₂, ordinal₂⟩ := coord
    have live₂ := (row₂.row store.batch checked (m := auxRule) (by simp [rows]) ⟨rfl, rfl⟩).active
    have scalar₂ := Header.header_read store.batch (base_check checked) h (live₂.request (bus := 222)
      (message := [c 59, c 90, c 174, c 171, c 156, c 117, c 114, c 159, c 144, c 165, c 147, c 153, c 162,
        c 168, c 177, c 192, c 108, c 180]) (by decide)) (first₂.trans first)
    simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar₂
    have size₂ : cell r₂.cur 114 = cell r.cur 99 := scalar₂.2.2.2.2.2.2.1
    have position₂ : (cell r₂.cur 56 + cell r₂.cur 114).val = (cell r.cur 99).val + a := by
      rw [index₂, size₂.trans size.symm]
      exact position
    have ruleRead := live₂.request (bus := 229)
      (message := [c 59, c 90, c 56 +ₑ c 114, c 111, c 66, c 150, c 183, c 93]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block₂, first₂, block, first] at ruleRead
    obtain ⟨y', z', recAt', ruleAt', ctorEq, fieldsEq, _⟩ :=
      base.rule_read store.batch (base_check checked) h ruleRead
    rw [position₂, recAt] at recAt'
    cases recAt'
    rw [ordinal₂, ordinalVal, ruleAt] at ruleAt'
    cases ruleAt'
    have auxRead := live₂.request (bus := 238) (message := [c 59, c 90, c 56, c 120, c 105, c 102]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block₂, first₂, block, first, index₂, index] at auxRead
    obtain ⟨x', at', containerEq, paramsEq, _⟩ := tables.aux_read store.batch checked h auxRead
    rw [indexVal, at_] at at'
    cases at'
    have owner := live₂.request (bus := 86) (message := [c 66, c 120, c 111]) (by decide)
    have data := live₂.request (bus := 85) (message := [c 66, c 105, c 150, c 204]) (by decide)
    simp only [List.map_cons, List.map_nil, total, ← ctorEq, ← containerEq, ordinal₂] at owner
    simp only [List.map_cons, List.map_nil, total, ← ctorEq, ← paramsEq, ← fieldsEq] at data
    refine ⟨owner, _, data, fun small => ?_⟩
    have rank : cell r₂.cur 199 = cell r₂.cur 90 := live₂.column (rhs := c 90) (by decide)
    have diff := live₂.bound (s := splitAt 17 ((k (-1) +ₑ c 199) +ₑ (c 204 *ₑ k (-1))) 205) (by decide) live₂.live
    rw [← first, ← first₂]
    exact rank_lt (live₂.natBound (col := 90) (by decide)) small diff (by simp only [splitAt, total, rank])
  · have tail := live.request (bus := 105) (message := [c 245, c 166 +ₑ c 196, c 233]) (by decide)
    have spine := live.request (bus := 15) (message := [c 85, c 118, c 59]) (by decide)
    simp only [List.map_cons, List.map_nil, total] at tail spine
    obtain ⟨piRow, piAt, ht, hx, hy, _⟩ := Apps.expr_at store live (start := 233) (by decide)
    obtain ⟨constRow, constAt, ht', hx', hy', _⟩ := Apps.expr_at store live (start := 118) (by decide)
    refine ⟨cell r'.cur 233, cell r'.cur 85, readExpr d traces (cell r'.cur 73), cell r'.cur 118, cell r'.cur 59,
      d.readLevels (cell r'.cur 254), ?_, ?_, spine, ?_⟩
    · rw [type, nIdx, ← prefix_, show cell r'.cur 196 + cell r'.cur 166 = cell r'.cur 166 + cell r'.cur 196 by grind]
      exact tail
    · rw [piAt]
      simp only [construct, ht, hx, hy, live.column (col := 234) (rhs := k 6) (by decide),
        live.column (col := 235) (rhs := c 85) (by decide), live.column (col := 236) (rhs := c 73) (by decide), total]
      rfl
    · rw [constAt, ← container]
      simp only [construct, ht', hx', hy', live.column (col := 119) (rhs := k 3) (by decide),
        live.column (col := 120) (rhs := c 136) (by decide), live.column (col := 121) (rhs := c 254) (by decide), total]
      rfl
  · rw [← container, ← block]
    exact live.request (bus := 46) (message := [c 136, c 66, k 0]) (by decide)
  · refine ⟨cell r'.cur 100, cell r'.cur 106, cell r'.cur 267, ?_, fun small => ?_⟩
    · rw [← container, ← numParams, ← numCtors]
      exact live.request (bus := 84) (message := [c 136, c 103, c 100, c 97, c 106, c 267]) (by decide)
    · have rank : cell r'.cur 260 = cell r'.cur 94 := live.column (rhs := c 94) (by decide)
      have diff := live.bound (s := splitAt 16 ((k (-1) +ₑ c 260) +ₑ (c 267 *ₑ k (-1))) 268) (by decide) live.live
      rw [← first]
      exact rank_lt firstBound small diff (by simp only [splitAt, total, rank])

end VLean.K.Nested.HeaderRest
