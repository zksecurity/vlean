import Proof.K.Nested.HeaderRest
import Proof.K.Nested.Classes.Reads
import Proof.K.Expressions.Closure

/-! The header lookups of the class rules, read from the recovered tables.

A header row determines the tables `H` (members and recursors) and `T` (slots and
classes). This file defines the class columns of `T` and proves
`Classes.HeaderReads` and `Classes.BlockArray` for the public block and the witness
built from these tables. The rows do not bound the universe parameters of a recursor
type: the bound comes from the slot store, whose records are closed below their
universe count. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Formation.ClassTables
open Swirl Expressions Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (level term)
open Judgment.Application (Store)
open Header (hdr)
open Shift (readTerm readTerms)
open Tables (blockNames)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {H : Header.Tables} {T : HeaderRest.Tables}
  {w : RelaxedWitness}

/-- The layout checks of the providers read here. -/
structure Checks (key : OracleCircuit) : Prop where
  header : HeaderRest.checkInventory key = true
  take : ArrayOps.checkTake key = true
  concat : Judgment.Stuck.checkConcat key = true
  get : Arrays.checkGet key = true
  levels : Levels.checkAir key = true
  levelParams : HeaderRest.checkLevelParams key = true
  slots : Slot.checkInventory key = true

/-! ## The columns -/

/-- The class columns of the recovered tables. An index outside a table reads a default. -/
def classRows (d : Decoders) (traces : List (Option Trace)) (T : HeaderRest.Tables) :
    Classes.ClassRows where
  count := T.classes.length
  ind i := (T.classes[i]?.map fun x => d.slot x.ind).getD 0
  lvls i := (T.classes[i]?.map fun x => Arrays.readLevels traces x.lvls).getD []
  ds i := (T.classes[i]?.map fun x => Arrays.readArray d traces x.ds).getD []
  numParams i := (T.classes[i]?.map (·.numParams.val)).getD 0
  numIndices i := (T.classes[i]?.map (·.numIndices.val)).getD 0
  member i := (T.classes[i]?.map (·.member.val)).getD 0
  numCtors i := (T.classes[i]?.map (·.ctors.length)).getD 0
  ctor i n := ((T.classes[i]?.bind (·.ctors[n]?)).map fun y => (d.slot y.slot, y.numFields.val)).getD (0, 0)

/-- The class column of the slots. -/
def slotClass (T : HeaderRest.Tables) (s : Nat) : Nat := (T.slots[s]?.map (·.cls.val)).getD 0

/-! ## The recursor types -/

/-- The type of a slot lookup is closed below the universe count of the slot. -/
theorem slot_closed (store : Store key params pvs heights traces events d)
    (slots : Slot.checkInventory key = true) {slot arity type : F} {kind rank : Option F}
    (read : Header.SlotRead events slot kind arity type rank) :
    Closed arity.val (readExpr d traces type) := by
  obtain ⟨_, _, _, _, _, _, sent, _⟩ := read
  obtain ⟨_, balance, external⟩ := store.batch.balance
  exact (Slot.closure_of_lookup (Generated.decodeCheckedKernel_iff.mp store.batch.decoded).1 slots
    store.batch.evaluation balance external store.batch.bounds sent).1.closed
      (store.batch.slotReading store.expressions store.agrees) rfl

/-- The block represents the tables. Its members and counts do not depend on the
witness, so the slot and class tables are empty here. -/
private theorem block_represents (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H) :
    Header.Represents d traces r H (H.publicBlock d traces r names isK)
      (HeaderRest.Tables.witness ⟨[], [], [], []⟩ H d traces r (H.publicBlock d traces r names isK)
        fun _ => ([], .bvar 0)) :=
  Header.publicBlock_represents names isK store (HeaderRest.base_check checks.header) checks.get reader row base rfl

/-- A recursor type of the block mentions only the universes of the recursor. -/
theorem recursor_bound (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H) :
    ∀ x ∈ (H.publicBlock d traces r names isK).recursors, Core.exprLpb x.constant.type ≤
      (H.publicBlock d traces r names isK).original.numUniverses +
        (H.publicBlock d traces r names isK).original.large.toNat := by
  have checked := HeaderRest.base_check checks.header
  have block := block_represents store checks reader names isK row base
  intro x mem
  rw [Header.publicBlock_recursors names isK store checked checks.get reader row base] at mem
  obtain ⟨y, listed, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp listed
  have closed := slot_closed store checks.slots
    (Header.rec_facts store checked checks.get reader row base at_).slot
  have live := row.active
  have small := live.natBound (col := 102) (by decide)
  have small' := live.natBound (col := 136) (by decide)
  rw [block.numUniverses, block.large, Nat.add_comm]
  refine closed.2.2.trans (Nat.le_of_eq ?_)
  rw [Fin.val_add]
  omega

/-! ## The block array -/

/-- The block array lists the formers in the order of the members. -/
theorem blockArray (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H) :
    Classes.BlockArray d traces (cell r.cur 56) (H.publicBlock d traces r names isK) := by
  have checked := HeaderRest.base_check checks.header
  have block := block_represents store checks reader names isK row base
  have indices : (H.publicBlock d traces r names isK).original.members.map (·.former.index) =
      H.members.map fun x => d.slot x.slot := by
    simpa [Header.memberFields, Header.MemData.fields, Function.comp_def] using
      congrArg (List.map (·.1)) block.members
  have entries : (H.publicBlock d traces r names isK).original.members.map
      (fun m => VLean.Expr.const m.former.index []) =
        (H.members.map fun x => d.slot x.slot).map (.const · []) := by
    rw [← indices, List.map_map]
    rfl
  rw [Classes.BlockArray, entries]
  apply List.ext_getElem?
  intro t
  rcases Nat.lt_or_ge t H.members.length with lt | ge
  · have at_ := List.getElem?_eq_getElem lt
    rw [(Header.member_facts store checked checks.get reader row base at_).former, List.getElem?_map,
      List.getElem?_map, at_]
    rfl
  · rw [List.getElem?_eq_none (by
        rw [(Header.header_facts store row).block_length, ← base.members_length]; exact ge),
      List.getElem?_eq_none (by simpa using ge)]

/-! ## The lookups -/

/-- The levels `[param L, …]` name the universes of the block. -/
private theorem shifted_names (large : Bool) (n : Nat) :
    (HeaderRest.levelRange large.toNat n).map (level (blockNames large)) = (formals n).map .param := by
  cases large <;> simp [HeaderRest.levelRange, blockNames, indexNames, formals, level, Function.comp_def]

/-- The unit reads of the header buses at the key of a header row. The witness is any
one with the contents of the tables. -/
theorem headerReads (store : Store key params pvs heights traces events d) (checks : Checks key)
    (reader : d.readLevels = Arrays.readLevels traces) (reader' : d.readLevel = Levels.read traces)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (rep : HeaderRest.Represents d traces r H T (H.publicBlock d traces r names isK) w) :
    Classes.HeaderReads events d traces (cell r.cur 56) (cell r.cur 80)
      (H.publicBlock d traces r names isK) w (classRows d traces T) (slotClass T) := by
  have batch := store.batch
  have checked := HeaderRest.base_check checks.header
  have block := Header.publicBlock_represents names isK store checked checks.get reader row base rep.gtys
  have view := Header.blockTables batch checked row base block
  have recs := Header.publicBlock_recursors names isK store checked checks.get reader row base
  constructor
  · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
    have read := Header.header_read batch checked row sent rfl
    simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at read
    obtain ⟨_, _, _, _, rfl, _, rfl, rfl, _, rfl, rfl, _, _, _, rfl, rfl, _⟩ := read
    refine ⟨block.numParams, ?_, Header.publicBlock_recPrefix names isK store checked checks.get reader row base,
      by rw [recs, List.length_map, base.recs_length], by rw [rep.recCls, List.length_map, base.recs_length],
      by rw [rep.slots, List.length_map, tables.slots_length], tables.classes_length, ?_⟩
    · rw [← base.members_length]
      simpa using congrArg List.length block.members
    · rw [rep.sort, reader']
      rfl
  · intro ps holes tHoles phs chs idLv shLv recLv elim ns rs apps sent
    have read := Header.header_arrays_read batch checked row sent rfl
    simp only [Header.hdrArrays, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, rfl, _, _, _, _, _, rfl, _⟩ := read
    refine ⟨rep.params.symm, ?_⟩
    rw [(HeaderRest.header_levels store checks.header checks.take checks.concat checks.levels
      checks.levelParams row).shifted, ← block.numUniverses, ← block.large]
    exact shifted_names _ _
  · intro i slot ni nc ty typer sent
    obtain ⟨m, at_, index, indices, count, _⟩ := view.members sent
    exact ⟨m, at_, index, indices, count⟩
  · intro i n slot nf ty typer sent
    obtain ⟨m, x, at_, ctorAt, index, fields, _⟩ := view.constructors sent
    exact ⟨m, x, at_, ctorAt, index, fields⟩
  · intro i slot ni tgt nr ty cls gty sent
    obtain ⟨x, at_, _, rfl, _, _, rfl, rfl, _⟩ := base.rec_read batch checked row sent
    have found : (H.publicBlock d traces r names isK).recursors[i.val]? = some (x.record d traces names) := by
      rw [recs, List.getElem?_map, at_]
      rfl
    exact ⟨_, found, rfl, Typing.term_recursorFormals _
      (recursor_bound store checks reader names isK row base _ (List.mem_of_getElem? found)),
      by rw [rep.recCls, List.getElem?_map, at_]; rfl⟩
  · intro s motive ind lvls ds cls ctor nIhs sent
    obtain ⟨x, at_, _, _, _, _, cls', _⟩ := tables.slot_read batch checks.header row sent
    rcases rep.slot_read tables batch checks.header row sent with ⟨one, found⟩ | ⟨zero, ihs, count, found⟩
    · refine .inl ⟨one, by simp [slotClass, at_, cls'], found.trans ?_⟩
      rw [HeaderRest.readLv, reader]
      rfl
    · exact .inr ⟨zero, ihs, count, found⟩
  · exact rep.ih_read tables store checks.header checks.get checks.levels reader' row
  · intro i ind lvls ds np ni member nc ty sent
    obtain ⟨x, at_, rfl, rfl, rfl, rfl, rfl, rfl, count, _⟩ := tables.cls_read batch checks.header row sent
    simp [classRows, at_, count]
  · intro i n slot nf sent
    obtain ⟨x, y, at_, ctorAt, rfl, rfl⟩ := tables.clsCtor_read batch checks.header row sent
    simp [classRows, at_, ctorAt]

end VLean.K.Nested.Formation.ClassTables
