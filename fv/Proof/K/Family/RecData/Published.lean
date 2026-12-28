import Proof.K.Family.RecData.Request
import Proof.K.Family.Decoded
import Proof.K.Family.Empty
import Proof.K.Family.Direct.Published
import Proof.K.Nested.Publication.Published

/-! The block behind a local answer. The row that answers a RecData request
at a nonzero rank publishes a recursor of one block of this batch, and the
message has the values that the publication of the block gives: the prefix of
the block, the index count of the member and the last rank of the block. The
blocks are the sealed ordinary block of the row, the block of the empty or
the direct rule, and the public block of the nested header. A RecK request
names a recursor whose member has `isK = true`.

The only further premise is the finished constructor loop of a direct rule,
because the block of that rule is a function of the constructors that the
loop lists. Rank zero belongs to the imported rows alone. -/

set_option autoImplicit false
namespace VLean.K.Family.RecData
open Swirl Core Core.Families
open Expressions hiding childDifference
open ExportCore (ActiveRow)
open Judgment.Normal (Active)
open Judgment.Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {d : Decoders} {a : Air} {r : Frame} {id pre np ni rank : F}

/-! ### What a publication says -/

/-- The recursor `i` of the block has this prefix and index count. -/
def BlockRecord (b : Block) (i pre ni : Nat) : Prop :=
  ∃ m ∈ b.members, m.recursor.index = i ∧ pre = b.recPrefix ∧ ni = m.numIndices

/-- The recursor `i` of the block has the K rule. -/
def BlockK (b : Block) (i np : Nat) : Prop :=
  ∃ m ∈ b.members, m.recursor.index = i ∧ m.isK = true ∧ np = b.numParams

/-- The same as `BlockRecord` for the original and auxiliary recursors of a
nested block. -/
def NestedRecord (p : Nested.PublicBlock) (i pre ni : Nat) : Prop :=
  ∃ x ∈ p.recursors, x.constant.index = i ∧ pre = p.recPrefix ∧ ni = x.numIndices

theorem BlockRecord.recData {b : Block} {i pre ni : Nat} (h : BlockRecord b i pre ni) (roles : Roles)
    (Γ : Context) (q : Nat) : (Families.published roles Γ b).1.recData i pre ni q := by
  obtain ⟨m, mem, index, counts⟩ := h
  exact .inr ⟨m, mem, index, counts⟩

theorem BlockK.recK {b : Block} {i np : Nat} (h : BlockK b i np) (roles : Roles) (Γ : Context) (q : Nat) :
    (Families.published roles Γ b).2.recK i np q := by
  obtain ⟨m, mem, index, flag, count⟩ := h
  exact .inr ⟨m, mem, index, flag, count⟩

theorem NestedRecord.recData {p : Nested.PublicBlock} {i pre ni : Nat} (h : NestedRecord p i pre ni)
    (roles : Roles) (Γ : Context) (q : Nat) : (p.published Γ roles).1.recData i pre ni q := by
  obtain ⟨x, mem, index, counts⟩ := h
  exact .inr ⟨x, mem, index, counts⟩

/-! ### The checks and the blocks -/

/-- The inventories of the local rows. -/
structure Checks (key : OracleCircuit) : Prop where
  requests : checkInventory key = true
  sealing : Seal.checkInventory key = true
  member : Member.checkInventory key = true
  empty : Empty.checkInventory key = true
  direct : Direct.checkRows key = true
  nested : Nested.Publication.checkInventory key = true
  get : Arrays.checkGet key = true
  level : Levels.checkAir key = true

def checkBlocks (key : OracleCircuit) : Bool :=
  checkInventory key && Seal.checkInventory key && Member.checkInventory key &&
    Empty.checkInventory key && Direct.checkRows key && Nested.Publication.checkInventory key &&
    Arrays.checkGet key && Levels.checkAir key

theorem Checks.of_check (checked : checkBlocks key = true) : Checks key := by
  simp only [checkBlocks, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := checked
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The local block with the recursor of a RecData request. -/
inductive DataBlock (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (id pre ni rank : F) : Prop
  | ordinary {j : Nat} {g : Frame} {es : List Seal.Entry}
      (row : Seal.Row key params pvs traces events Seal.group j g)
      (sealed : Seal.Block key params pvs d traces events g es) (own : rank = cell g.cur 90)
      (record : ∀ labels, BlockRecord (Decoded.block d traces labels g es) (d.slot id) pre.val ni.val)
  | empty {r : Frame} (active : Active params events Empty.rule r) (own : rank = cell r.cur 68)
      (record : ∀ name, BlockRecord (Empty.block d traces name r) (d.slot id) pre.val ni.val)
  | direct {t : Direct.Kind} {r : Frame} (active : Active params events (Direct.rule t) r)
      (own : rank = cell r.cur 97)
      (record : ∀ {annotations Δ log cs minors},
        Direct.Loop annotations Δ d traces events log (Direct.site t r) cs minors →
        ∀ name, BlockRecord (Direct.block d traces name t r cs) (d.slot id) pre.val ni.val)
  | nested {j : Nat} {g : Frame} {T : Nested.Header.Tables}
      (row : Nested.Header.Row key params pvs traces events Nested.Header.hdr j g)
      (tables : Nested.Header.Recovers key params pvs traces events g T)
      (certified : Nested.Publication.Certified events g) (own : rank = cell g.cur 167)
      (record : ∀ names isK,
        NestedRecord (T.publicBlock d traces g names isK) (d.slot id) pre.val ni.val)

/-- The local block with the recursor of a RecK request. -/
inductive KBlock (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (id np rank : F) : Prop
  | ordinary {j : Nat} {g : Frame} {es : List Seal.Entry}
      (row : Seal.Row key params pvs traces events Seal.group j g)
      (sealed : Seal.Block key params pvs d traces events g es) (own : rank = cell g.cur 90)
      (record : ∀ labels, BlockK (Decoded.block d traces labels g es) (d.slot id) np.val)
  | prop {r : Frame} (active : Active params events (Direct.rule .prop) r) (own : rank = cell r.cur 97)
      (record : ∀ name cs, BlockK (Direct.block d traces name .prop r cs) (d.slot id) np.val)

/-! ### Ordinary blocks -/

section Ordinary
variable (checks : Checks key) (store : Store key params pvs heights traces events d)
  (levels : d.readLevels = Arrays.readLevels traces)
include checks store levels

/-- The selected row is a member row of the block sealed at its rank. -/
private theorem ordinary_entry (source : Source key params pvs traces events .ordinary a r out) :
    ∃ (j : Nat) (g : Frame) (es : List Seal.Entry) (e : Seal.Entry) (n : Nat),
      Seal.Row key params pvs traces events Seal.group j g ∧
      Seal.Block key params pvs d traces events g es ∧ es[n]? = some e ∧ e.row.2 = r := by
  obtain ⟨i, place⟩ := source.place
  have row : Seal.Row key params pvs traces events Seal.member i r :=
    Seal.row_of_selected store.batch checks.sealing (by simp [Seal.rows]) place source.columns.live
  obtain ⟨j, g, es, e, block, sealed, at_, same⟩ :=
    Seal.block_of_member store checks.sealing checks.get checks.level levels row
  exact ⟨j, g, es, e, _, block, sealed, at_, congrArg Prod.snd same⟩

omit levels in
private theorem ordinary_prefix {g : Frame} {es : List Seal.Entry} {e : Seal.Entry} {n : Nat}
    (labels : Nat → ConLeche.Name) (sealed : Seal.Block key params pvs d traces events g es)
    (at_ : es[n]? = some e) :
    (cell e.row.2.cur 26 + cell e.row.2.cur 163 + cell e.row.2.cur 223).val =
      (Decoded.block d traces labels g es).recPrefix ∧
    (cell e.row.2.cur 223).val = (Decoded.block d traces labels g es).numParams := by
  have own := (sealed.rows.entry at_).1
  have active := Decoded.active checks.member store.batch own
  have shared := Decoded.shared_at sealed.rows at_
  obtain ⟨types, small⟩ := active.arrayLength store (start := 22) (by decide)
  obtain ⟨minors, small'⟩ := own.active.arrayLength store (start := 159) (by decide)
  obtain ⟨parameters, small''⟩ := active.arrayLength store (start := 219) (by decide)
  have motives : (Arrays.readArray d traces (cell g.cur 19)).length = es.length := by
    rw [sealed.lists.former_terms, List.length_map]
  have premises : (Arrays.readArray d traces (cell g.cur 39)).length =
      (es.map fun e => e.ctors.length).sum := by
    rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell g.cur 39) = _ from sealed.lists.minors]
    simp [List.length_flatMap]
  have total : (Decoded.block d traces labels g es).constructors.length =
      (es.map fun e => e.ctors.length).sum := by
    have fst : ∀ (l : List Families.Member) (n : Nat),
        ((l.zipIdx n).map fun x => x.1.ctors.length).sum = (l.map fun m => m.ctors.length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons m l ih => intro n; simp [ih]
    simp only [Block.constructors, List.length_flatMap, List.length_map, List.length_zipIdx]
    rw [fst]
    simp [Decoded.block, Decoded.member, Function.comp_def]
  rw [shared.types, motives] at types
  rw [shared.minors, premises] at minors
  rw [shared.params] at parameters
  refine ⟨?_, parameters.symm⟩
  rw [Block.recPrefix, total, Fin.val_add, Fin.val_add]
  change _ = (Arrays.readArray d traces (cell g.cur 53)).length + (es.map _).length + _
  rw [List.length_map, parameters, types, minors]
  simp only [Nat.reduceAdd] at small small' small'' ⊢
  omega

private theorem ordinary_data (source : Source key params pvs traces events .ordinary a r out) :
    DataBlock key params pvs traces events d (cell r.cur 233)
      (cell r.cur 26 + cell r.cur 163 + cell r.cur 223) (cell r.cur 114) (cell r.cur 372) := by
  obtain ⟨j, g, es, e, n, block, sealed, at_, rfl⟩ := ordinary_entry checks store levels source
  refine .ordinary block sealed (Decoded.shared_at sealed.rows at_).rank fun labels =>
    ⟨_, List.mem_of_getElem? (Decoded.member_at at_), rfl,
      (ordinary_prefix checks store labels sealed at_).1, ?_⟩
  exact ((Decoded.active checks.member store.batch (sealed.rows.entry at_).1).arrayLength store
    (start := 110) (by decide)).1.symm

private theorem ordinary_k (source : Source key params pvs traces events .ordinary a r out)
    (flag : cell r.cur 86 = 1) :
    KBlock key params pvs traces events d (cell r.cur 233) (cell r.cur 223) (cell r.cur 372) := by
  obtain ⟨j, g, es, e, n, block, sealed, at_, rfl⟩ := ordinary_entry checks store levels source
  exact .ordinary block sealed (Decoded.shared_at sealed.rows at_).rank fun labels =>
    ⟨_, List.mem_of_getElem? (Decoded.member_at at_), rfl, decide_eq_true flag,
      (ordinary_prefix checks store labels sealed at_).2⟩

end Ordinary

/-! ### The empty and the direct rules -/

private theorem empty_active (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (source : Source key params pvs traces events .empty a r out) : Active params events Empty.rule r :=
  Empty.active_of_row checks.empty batch.bounds source.member (source.active (by decide)) ⟨rfl, rfl⟩

private theorem direct_active (checks : Checks key) (batch : Batch key params pvs heights traces events)
    {t : Direct.Kind} (source : Source key params pvs traces events (.direct t) a r out) :
    Active params events (Direct.rule t) r :=
  Direct.active_of_row checks.direct batch.bounds source.member
    (source.active (by cases t <;> decide)) (by cases t <;> exact ⟨rfl, rfl⟩)

private theorem direct_data (store : Store key params pvs heights traces events d) {t : Direct.Kind}
    (active : Active params events (Direct.rule t) r) :
    DataBlock key params pvs traces events d (cell r.cur 48) (1 + cell r.cur 36) 0 (cell r.cur 97) := by
  refine .direct active rfl fun loop name => ⟨_, List.mem_cons_self .., rfl, ?_, rfl⟩
  obtain ⟨count, small⟩ := Direct.count_eq store active loop
  rw [valAddOne (count ▸ small), count]
  simp [Block.recPrefix, Block.constructors, Direct.block, Direct.member, Nat.add_comm]

/-! ### Nested blocks -/

local notation "c" => Swirl.Expr.cur

section Nested
open Nested.Header (hdr header_read tables_of_read publicBlock_recursors publicBlock_recPrefix)
open Nested.Publication (header_checked publisher_active publishType publishAux publishers)

variable (checks : Checks key) (store : Store key params pvs heights traces events d)
  (levels : d.readLevels = Arrays.readLevels traces)
include checks store levels

private theorem nested_record {g : Frame} {j : Nat} {T : Nested.Header.Tables}
    {i slot nIdx tgt nRules type cls gty : F}
    (row : Nested.Header.Row key params pvs traces events hdr j g)
    (tables : Nested.Header.Recovers key params pvs traces events g T)
    (read : ((228, [cell g.cur 56, cell g.cur 80, i, slot, nIdx, tgt, nRules, type, cls, gty]),
      (1 : F)) ∈ events)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) :
    NestedRecord (T.publicBlock d traces g names isK) (d.slot slot) (cell g.cur 176).val nIdx.val := by
  have header := header_checked checks.nested
  obtain ⟨x, at_, rfl, rfl, _⟩ := tables.rec_read store.batch header row read
  refine ⟨x.record d traces names, ?_, rfl, ?_, rfl⟩
  · rw [publicBlock_recursors names isK store header checks.get levels row tables]
    exact List.mem_map_of_mem (List.mem_of_getElem? at_)
  · exact (publicBlock_recPrefix names isK store header checks.get levels row tables).symm

private theorem original_data (source : Source key params pvs traces events .original a r out) :
    DataBlock key params pvs traces events d (cell r.cur 184) (cell r.cur 220) (cell r.cur 178)
      (cell r.cur 236) := by
  have header := header_checked checks.nested
  have live : Active params events publishType r :=
    publisher_active store.batch checks.nested (by simp [publishers]) source.member source.airId
      source.accepted source.included source.columns.live
  have scalar := live.request (bus := 222)
    (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148,
      c 154, c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide))
  obtain ⟨j, g, T, row, block, first, tables, _⟩ := tables_of_read store.batch header scalar
  have same := header_read store.batch header row scalar first.symm
  simp only [hdr, Nested.Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at same
  have rank := live.column (col := 236) (rhs := c 163) (List.mem_append_left _ (by decide))
  have read := live.request (bus := 228)
    (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
    (List.mem_append_left _ (by decide))
  simp only [List.map_cons, List.map_nil, total] at read rank
  rw [same.1, same.2.1] at read
  have certified := Nested.Publication.certified_of_admission store.batch checks.nested row
    (Nested.Publication.RecursorRow.admission store.batch checks.nested
      (.inl ⟨live, block.symm, first.symm, rfl⟩))
  refine .nested row tables certified (rank.trans same.2.2.1) fun names isK => ?_
  rw [same.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact nested_record checks store levels row tables read names isK

private theorem auxiliary_data (source : Source key params pvs traces events .auxiliary a r out) :
    DataBlock key params pvs traces events d (cell r.cur 176) (cell r.cur 218) (cell r.cur 167)
      (cell r.cur 234) := by
  have header := header_checked checks.nested
  have live : Active params events publishAux r :=
    publisher_active store.batch checks.nested (by simp [publishers]) source.member source.airId
      source.accepted source.included source.columns.live
  have scalar := live.request (bus := 222)
    (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116, c 134, c 122, c 140, c 125, c 128, c 137,
      c 143, c 218, c 224, c 113, c 221]) (List.mem_append_left _ (by decide))
  obtain ⟨j, g, T, row, block, first, tables, _⟩ := tables_of_read store.batch header scalar
  have same := header_read store.batch header row scalar first.symm
  simp only [hdr, Nested.Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at same
  have rank := live.column (col := 234) (rhs := c 152) (List.mem_append_left _ (by decide))
  have read := live.request (bus := 228)
    (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
    (List.mem_append_left _ (by decide))
  simp only [List.map_cons, List.map_nil, total] at read rank
  rw [same.1, same.2.1] at read
  have certified := Nested.Publication.certified_of_admission store.batch checks.nested row
    (Nested.Publication.RecursorRow.admission store.batch checks.nested
      (.inr ⟨live, block.symm, first.symm, rfl⟩))
  refine .nested row tables certified (rank.trans same.2.2.1) fun names isK => ?_
  rw [same.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact nested_record checks store levels row tables read names isK

end Nested

/-! ### Every request -/

variable (checks : Checks key) (store : Store key params pvs heights traces events d)
  (levels : d.readLevels = Arrays.readLevels traces)
include checks store levels

/-- A selected local row is the row of a recursor of its block. -/
theorem dataBlock_of_source {p : Provider} (here : p ≠ .imported)
    (source : Source key params pvs traces events p a r out) :
    DataBlock key params pvs traces events d (cell r.cur p.slot) (total params r p.recPrefix)
      (total params r p.numIndices) (total params r p.rank) := by
  cases p
  case imported => exact absurd rfl here
  case ordinary => exact ordinary_data checks store levels source
  case empty =>
    exact .empty (empty_active checks store.batch source) rfl fun name => ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩
  case positive => exact direct_data store (direct_active checks store.batch (t := .positive) source)
  case prop => exact direct_data store (direct_active checks store.batch (t := .prop) source)
  case original => exact original_data checks store levels source
  case auxiliary => exact auxiliary_data checks store levels source

/-- With a K flag of 1 the member has the K rule. -/
theorem kBlock_of_source {p : Provider} (here : p ≠ .imported)
    (source : Source key params pvs traces events p a r out) (flag : total params r p.isK = 1) :
    KBlock key params pvs traces events d (cell r.cur p.slot) (total params r p.numParams)
      (total params r p.rank) := by
  cases p
  case imported => exact absurd rfl here
  case ordinary => exact ordinary_k checks store levels source flag
  case prop =>
    exact .prop (direct_active checks store.batch (t := .prop) source) rfl fun name cs =>
      ⟨_, List.mem_cons_self .., rfl, decide_eq_true flag, rfl⟩
  all_goals exact absurd (show (0 : F) = 1 from flag) (by decide)

/-- **RecData.** An imported row answers the request at rank zero, or a local
block publishes exactly these values. -/
theorem dataBlock_of_recData (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ events) :
    (rank = 0 ∧ ∃ a r out, Source key params pvs traces events .imported a r out ∧ cell r.cur 1 = id ∧
      pre = cell r.cur 68 + cell r.cur 74 + cell r.cur 77 ∧ ni = cell r.cur 71) ∨
    DataBlock key params pvs traces events d id pre ni rank := by
  obtain ⟨p, a, r, out, source, message⟩ := source_of_recData store.batch checks.requests sent
  obtain ⟨rfl, rfl, rfl, rfl⟩ := data_fields message
  by_cases here : p = .imported
  · subst here
    exact .inl ⟨rfl, _, _, _, source, rfl, rfl, rfl⟩
  · exact .inr (dataBlock_of_source checks store levels here source)

/-- **RecK.** The K flag of the imported row is 1, or the member of a local
block has the K rule. -/
theorem kBlock_of_recK (sent : ((83, [id, np, rank]), (1 : F)) ∈ events) :
    (rank = 0 ∧ ∃ a r out, Source key params pvs traces events .imported a r out ∧ cell r.cur 1 = id ∧
      np = cell r.cur 68 ∧ cell r.cur 80 = 1) ∨
    KBlock key params pvs traces events d id np rank := by
  obtain ⟨p, a, r, out, source, isK, message⟩ := source_of_recK store.batch checks.requests sent
  obtain ⟨rfl, rfl, rfl⟩ := k_fields message
  by_cases here : p = .imported
  · subst here
    exact .inl ⟨rfl, _, _, _, source, rfl, rfl, isK.isK (params := params)⟩
  · exact .inr (kBlock_of_source checks store levels here source isK.isK)

omit store levels in
/-- The rank of a local block is a positive 28-bit number. -/
theorem DataBlock.rank_bounds (batch : Batch key params pvs heights traces events)
    (h : DataBlock key params pvs traces events d id pre ni rank) : 0 < rank.val ∧ rank.val < 2 ^ 28 := by
  have spans := Seal.spans_check checks.sealing
  cases h with
  | ordinary row sealed own _ =>
    subst own
    have facts := sealed.seal_
    exact ⟨by have := facts.ready_lt; omega, facts.rank_bound⟩
  | empty active own _ =>
    subst own
    obtain ⟨first, less, bound⟩ := Spans.staged_bounds batch spans
      (active.request (bus := 59) (message := [.lit 1, .lit 0, c 32, c 68]) (by decide))
    exact ⟨Nat.lt_trans first less, bound⟩
  | direct active own _ =>
    rename_i t _ _
    subst own
    obtain ⟨first, less, bound⟩ := Spans.staged_bounds batch spans
      (active.request (bus := 59) (message := [.lit 1, c 32, c 39, c 97]) (by cases t <;> decide))
    exact ⟨Nat.lt_trans first less, bound⟩
  | nested row tables certified own _ =>
    subst own
    obtain ⟨first, less, bound⟩ := Spans.staged_bounds batch spans certified.span
    exact ⟨Nat.lt_trans first less, bound⟩

omit store levels in
theorem KBlock.rank_bounds (batch : Batch key params pvs heights traces events)
    (h : KBlock key params pvs traces events d id np rank) : 0 < rank.val ∧ rank.val < 2 ^ 28 := by
  cases h with
  | ordinary row sealed own _ =>
    subst own
    have facts := sealed.seal_
    exact ⟨by have := facts.ready_lt; omega, facts.rank_bound⟩
  | prop active own _ =>
    subst own
    obtain ⟨first, less, bound⟩ := Spans.staged_bounds batch (Seal.spans_check checks.sealing)
      (active.request (bus := 59) (message := [.lit 1, c 32, c 39, c 97]) (by decide))
    exact ⟨Nat.lt_trans first less, bound⟩

/-- A RecData request at rank zero is answered by an imported row, and one at
another rank by a block of this batch. -/
theorem recData_at (sent : ((81, [id, pre, ni, rank]), (1 : F)) ∈ events) :
    (rank = 0 → ∃ a r out, Source key params pvs traces events .imported a r out ∧ cell r.cur 1 = id ∧
      pre = cell r.cur 68 + cell r.cur 74 + cell r.cur 77 ∧ ni = cell r.cur 71) ∧
    (rank ≠ 0 → DataBlock key params pvs traces events d id pre ni rank) := by
  rcases dataBlock_of_recData checks store levels sent with ⟨zero, row⟩ | block
  · exact ⟨fun _ => row, fun other => absurd zero other⟩
  · refine ⟨fun zero => ?_, fun _ => block⟩
    have := (block.rank_bounds checks store.batch).1
    rw [zero] at this
    exact absurd this (by decide)

/-- The same for a RecK request. -/
theorem recK_at (sent : ((83, [id, np, rank]), (1 : F)) ∈ events) :
    (rank = 0 → ∃ a r out, Source key params pvs traces events .imported a r out ∧ cell r.cur 1 = id ∧
      np = cell r.cur 68 ∧ cell r.cur 80 = 1) ∧
    (rank ≠ 0 → KBlock key params pvs traces events d id np rank) := by
  rcases kBlock_of_recK checks store levels sent with ⟨zero, row⟩ | block
  · exact ⟨fun _ => row, fun other => absurd zero other⟩
  · refine ⟨fun zero => ?_, fun _ => block⟩
    have := (block.rank_bounds checks store.batch).1
    rw [zero] at this
    exact absurd this (by decide)

end VLean.K.Family.RecData
