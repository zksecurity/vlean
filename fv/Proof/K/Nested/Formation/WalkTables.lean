import Proof.K.Nested.Formation.Recursors
import Proof.K.Nested.Formation.WalkTables.Placeholders

/-! The header, member, constructor and class lookups of the root walk.

`RootWalk.Outside` states what the walk reads from the inference and header families.
Here it is proved for the public block and the witness decoded from one header row.
The six table fields come from the rows of the batch. The declared constructor list of
a member (bus 252) also needs that the owner lookups (bus 86) name one constructor for
each parent and ordinal. This is `View.CtorPositions`, which the source tables of the
view family give. Slots are only compared through the indices which they denote, so no
injectivity of the slot decoder is needed. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.WalkTables
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Header (hdr)
open Infer (Unit)
open RootWalk (Outside walkBundle certificateBlock)
open Typing (levelNames)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {refs : References} {log : Log} {arena : Nat → Vector F 8}
  {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables}

/-- The layout checks of the providers which these lookups read. -/
structure WalkChecks (key : OracleCircuit) : Prop where
  typing : Typing.Checks key
  header : SealMembers.HeaderChecks key
  tables : ClassTables.Checks key
  placeholders : checkPlaceholders key = true

theorem walkChecks_of_formation (inv : Checks key) (placeholders : checkPlaceholders key = true) :
    WalkChecks key :=
  ⟨inv.members.typing, inv.members.header, inv.tables, placeholders⟩

/-! ## The block -/

/-- A block with a member has the universe names of its formers. -/
theorem shape_lps (p : PublicBlock) (s : ConLeche.Level) (some : p.original.members ≠ []) :
    (shape p s).lps = formals p.original.numUniverses := by
  cases members : p.original.members with
  | nil => exact absurd members some
  | cons m ms => simp [ConLeche.BlockShape.lps, shape, members, encodeConstant]

/-- The header stores as many members as its member table, and at least one. -/
theorem members_ne_nil (store : Store key params pvs heights traces events d)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (data : Header.Represents d traces r H p w) : p.original.members ≠ [] := by
  intro none
  have size := congrArg List.length data.members
  have pos := (Header.header_facts store row).members_pos
  rw [none, ← base.members_length] at *
  simp at size
  omega

/-- Instantiating the parameters of a block at themselves keeps the type. -/
theorem typeOf_constructor (some : p.original.members ≠ []) (x : Constructor) :
    (certificateBlock roles src p w).typeOf
        (encodeConstant (formals p.original.numUniverses) x.toConstant, x.numFields) =
      encode (formals p.original.numUniverses) x.type := by
  change (encode (formals p.original.numUniverses) x.type).instantiateLevelParams
    (formals p.original.numUniverses) ((shape p w.sort).lps.map .param) = _
  rw [shape_lps p w.sort some, ConLeche.Expr.instantiateLevelParams_self]

/-! ## The declared constructors -/

/-- The constructors which the declaration table lists for a member are those of the
block. The owner requests of the constructor rows fix each entry. -/
theorem ctorList_of_member (store : Store key params pvs heights traces events d)
    (header : Header.checkInventory key = true) (view : View.checkInventory key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (data : Header.Represents d traces r H p w)
    {ctors : Nat → List Constant} (positions : View.CtorPositions events d ctors)
    {slot n cs : F} (sent : Unit events 252 [slot, n, cs])
    {m : Core.Families.Member} (mem : m ∈ p.original.members) (index : m.former.index = d.slot slot)
    (count : m.ctors.length = n.val) :
    Arrays.readArray d traces cs = m.ctors.map fun x => .const x.index [] := by
  have listed := List.mem_map_of_mem (f := Header.memberFields) mem
  rw [data.members] at listed
  obtain ⟨x, among, same⟩ := List.mem_map.mp listed
  obtain ⟨t, at_⟩ := List.getElem?_of_mem among
  simp only [Header.memberFields, Header.MemData.fields, Prod.mk.injEq] at same
  obtain ⟨parent, _, _, entries⟩ := same
  rw [index] at parent
  have size : x.ctors.length = n.val := by
    have := congrArg List.length entries
    simpa [count] using this
  rw [(View.ctorList_of_request store view reader positions sent).1]
  have bound := (View.ctorList_of_request store view reader positions sent).2
  have each (i : Nat) (lt : i < n.val) :
      ((ctors (d.slot slot))[i]?).map (·.index) = (m.ctors[i]?).map (·.index) := by
    have ctorAt := List.getElem?_eq_getElem (size.symm ▸ lt : i < x.ctors.length)
    obtain ⟨entry, found, eq⟩ := positions (Header.ctor_facts store.batch header row base at_ ctorAt).owner
    rw [parent, Header.val_ofNat lt] at found
    have own := congrArg (fun l => (l[i]?).map (·.1)) entries
    simp only [List.getElem?_map, ctorAt, Option.map_map, Option.map_some] at own
    rw [found, Option.map_some, eq]
    exact own
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i n.val with lt | ge
  · have eq := congrArg (Option.map fun i : Nat => VLean.Expr.const i []) (each i lt)
    simp only [Option.map_map] at eq
    simp only [List.getElem?_map, List.getElem?_take_of_lt lt]
    exact eq
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## The lookups -/

/-- The lookups of the root walk at the block and the witness of one header row. -/
theorem outside_of_header (set : Compare.Setting key params pvs heights traces events d)
    (checks : WalkChecks key)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    {ctors : Nat → List Constant} (positions : View.CtorPositions events d ctors) :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p (ClassTables.constructorDecl src.environment p)
    Typing.BlockScope before p →
    Infer.Reads events d traces (cell r.cur 56) (cell r.cur 80) 1 (walkBundle roles src p) →
    Outside events d traces (cell r.cur 56) (cell r.cur 80) (walkBundle roles src p)
      (certificateBlock roles src p w) := by
  intro p w scope infer
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have store := set.store
  have batch := store.batch
  have rest := checks.tables.header
  have header := HeaderRest.base_check rest
  have rep : HeaderRest.Represents d traces r H T p w := HeaderRest.witness_represents d traces r H T p _
  have data : Header.Represents d traces r H p w := Header.publicBlock_represents names isK store header
    checks.tables.get set.readLevels row base rep.gtys
  have block := Header.blockTables batch header row base data
  have entries : SealMembers.EntryReads events d traces (cell r.cur 56) (cell r.cur 80) p w :=
    SealMembers.entryReads_of_header set checks.typing checks.header row base names isK rep.sort rep.params
  have some := members_ne_nil store row base data
  have lps := shape_lps p w.sort some
  constructor
  · exact infer
  · intro q nu np large members nr na ns nc nmin nrt nt rp sort isProp rec sent
    obtain ⟨universes, parameters, motive⟩ := block.header sent
    obtain ⟨_, _, result, flag, _⟩ := entries.header sent
    refine ⟨parameters, ?_, result.trans (by rw [set.readLevel]; rfl), flag⟩
    have sum : (large + nu).val = p.original.large.toNat + p.original.numUniverses := by
      have read := Header.header_read batch header row sent rfl
      simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
      obtain ⟨_, _, _, rfl, _, rfl, _⟩ := read
      have left := row.active.natBound (col := 102) (by decide)
      have right := row.active.natBound (col := 136) (by decide)
      rw [Fin.val_add, universes, motive]
      omega
    rw [sum, ← motive]
    exact lps.trans (Tables.paramNames_block _ _).symm
  · intro ps holes tHoles phs chs idLv shLv recLv elim ns recs apps sent
    obtain ⟨h1, h2, h3, h4⟩ := HeaderRest.outsideArrays (B := walkBundle roles src p) (same.symm ▸ store)
      rest checks.tables.take checks.tables.concat checks.tables.get checks.tables.levels
      checks.tables.levelParams rfl row base (same.symm ▸ data) (same.symm ▸ rep) sent
    have read := Header.header_arrays_read batch header row sent rfl
    simp only [Header.hdrArrays, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, _, _, rfl, _, _, _, _, _, rfl, _⟩ := read
    refine ⟨h1, h2, ?_, ?_, h3, h4⟩
    case refine_2 =>
      rw [Occur.readNames, same, entries.slots]
      simp only [certificateBlock, ConLeche.BlockShape.memberNames, shape, List.map_map]
      rfl
    have canonical := header_placeholders store checks.placeholders checks.tables.levels set.readLevel
      (levelNames p.original.large) row
    rw [← data.numParams] at canonical
    rw [Infer.readA, same]
    exact canonical
  · intro t slot nIdx nCtors ty tyR sent
    obtain ⟨m, at_, index, _, count, type⟩ := block.members sent
    refine ⟨_, by simp only [certificateBlock, shape, List.getElem?_map, at_, Option.map_some]; rfl,
      congrArg indexNames.constant index, by simpa using count, ?_⟩
    rw [Infer.readE, same]
    refine (SealMembers.shifted_type ?_ (entries.member sent)).trans ?_
    · rw [← type]
      exact SealMembers.former_bound scope.bounds at_
    · rw [← type]
      rfl
  · intro t n slot nF ty tyR sent
    obtain ⟨m, x, at_, ctorAt, index, fields, type⟩ := block.constructors sent
    refine ⟨_, (encodeConstant (formals p.original.numUniverses) x.toConstant, x.numFields),
      by simp only [certificateBlock, shape, List.getElem?_map, at_, Option.map_some]; rfl,
      by simp only [List.getElem?_map, ctorAt, Option.map_some], congrArg indexNames.constant index, fields, ?_⟩
    rw [typeOf_constructor some, Infer.readE, same, type]
    refine SealMembers.shifted_type ?_ (entries.ctor sent)
    rw [← type]
    exact SealMembers.ctor_bound scope.bounds at_ ctorAt
  · intro slot n cs sent M member name count
    obtain ⟨m, mem, rfl⟩ := List.mem_map.mp member
    have index : m.former.index = d.slot slot := (ConLeche.Name.num.inj name).2
    have read := ctorList_of_member store header checks.typing.view set.readLevels row base data positions
      sent mem index (by simpa using count)
    simp only [RootWalk.readN, Replace.readNames, same, read, List.map_map]
    rfl
  · intro i ind lvls ds nPc nIdx member nCtors formerTy sent
    obtain ⟨M, found, h1, h2, h3, h4, _⟩ := rep.class_read tables batch rest row sent
    refine ⟨M, found, h1, ?_, ?_, h4⟩
    · rw [h2, HeaderRest.readLv, set.readLevels]
      rfl
    · rw [h3, Infer.readA, same]
      rfl

/-- The same lookups on a checked batch, with the inputs of `formed_of_header`. The
inference premise comes from the typing providers at bundle 1, and the constructor
positions from the source tables of the view family. -/
theorem outside_of_batch (inv : Checks key) (placeholders : checkPlaceholders key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (source : View.SourceObservations before d events)
    (row : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    {roots : Digest → SourceGroup} {ctors : Nat → List Constant} :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p (ClassTables.constructorDecl src.environment p)
    let b := cell r.cur 56
    let f := cell r.cur 80
    (View.BlockTables events d traces b f p w →
      Typing.BatchFacts key params pvs traces events d refs log b f src p w) →
    Typing.BlockScope before p →
    Tables.ViewInputs key params pvs traces events d b f src p w roots ctors →
    Outside events d traces b f (walkBundle roles src p) (certificateBlock roles src p w) := by
  intro p w b f prior scope views
  have set := Typing.setting_of_batch inv.members.judgment inv.members.typing batch store
  have header := HeaderRest.base_check inv.tables.header
  have rep : HeaderRest.Represents d traces r H T p w := HeaderRest.witness_represents d traces r H T p _
  have data := Header.publicBlock_represents names isK set.store header inv.tables.get set.readLevels
    row base rep.gtys
  have facts := prior (Header.blockTables batch header row base data)
  have view := Typing.viewFacts_of_batch inv.members.judgment batch replay compress good store facts
  have normal := Typing.normalized_of_batch (roles := roles) inv.members.judgment inv.members.typing
    inv.members.norm inv.members.external batch replay compress good store facts scope source
  exact outside_of_header set (walkChecks_of_formation inv placeholders) row base tables names isK views.source.positions
    scope (Typing.infer_of_normalized set inv.members.typing view scope normal 1 (by decide))

end VLean.K.Nested.Formation.WalkTables
