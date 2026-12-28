import Proof.K.Family.Decoded.Layout

/-! The facts of a decoded block with its chosen syntax: the counts, the
position of the minor premises, the flags, the slot of every entry, and the
formation of the types before the block. -/

set_option autoImplicit false
namespace VLean.K.Family.Decoded
open Swirl Core Core.Families
open Expressions hiding childDifference
open Seal (Row)
open Member (Support)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry}
  {i j : Nat} {rest : Seal.Entry → Nat × Frame → MutualConstructorLayout} {Γ : Context}

/-! ### Counts -/

theorem member_count :
    (layout d traces rest r es).members.length = (block d traces labels r es).members.length := by
  simp [layout, block]

theorem ctor_count :
    (memberLayout d traces rest e).ctors.length = (member d traces labels e).ctors.length := by
  simp [memberLayout, Member.layout, member]

/-- The number of members is the column 23 of the seal. -/
theorem members_length (sealed : Seal.Block key params pvs d traces events r es) :
    (block d traces labels r es).members.length = (cell r.cur 23).val := by
  rw [← sealed.flags.size]
  simp [block]

/-- The prefix has the length at which the published recursor takes its indices. -/
theorem prefix_length : (layout d traces rest r es).prefixVars.length =
    (block d traces labels r es).recPrefix := by
  have fst : ∀ (l : List Families.Member) (n : Nat),
      ((l.zipIdx n).map fun x => x.1.ctors.length).sum = (l.map fun m => m.ctors.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih => intro n; simp [ih]
  rw [MutualLayout.prefixVars, List.length_append, List.length_append, Block.recPrefix, Block.constructors,
    List.length_flatMap, MutualLayout.motives, MutualLayout.minors, List.length_map, List.length_flatMap,
    member_count (labels := labels)]
  simp only [List.length_map, List.length_zipIdx]
  rw [fst]
  simp [layout, block, member, memberLayout, Member.layout, Function.comp_def]

/-- The offset 216 of a member counts the constructors of the members before it. -/
theorem offset_eq (sup : Support key params pvs heights traces events d)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) :
    (cell e.row.2.cur 216).val =
      (((layout d traces rest r es).members.take i).map fun ml => ml.ctors.length).sum := by
  have store := sup.tele.store
  rw [sealed.rows.members.offset store.batch store.arrays (i := i) (j := e.row.1) (m := e.row.2)
      (by rw [List.getElem?_map, at_]; rfl), layout, ← List.map_take, ← List.map_take, List.map_map,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x mem => ?_)
  have length := (sealed.rows.constructors x (List.mem_of_mem_take mem)).length
  simp [memberLayout, Member.layout, Seal.count, length]

/-- The minor premise of the constructor `n` of a member, in the order of the
minor premises of the block. -/
theorem minor_at (sup : Support key params pvs heights traces events d)
    (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) {n : Nat}
    {k : Nat × Frame} (at' : e.ctors[n]? = some k) :
    (layout d traces rest r es).minors[(cell e.row.2.cur 216).val + n]? =
      some (constructorLayout d traces (rest e k) k.2).minor := by
  have store := sup.tele.store
  have mem := List.mem_of_getElem? at_
  obtain ⟨own, index, same⟩ := (sealed.rows.constructors e mem).row at'
  have read := (Seal.ctor_reads store sup.tele.gets sup.levels own).minor_at
  have context (n : Nat) := congrArg (fun l : List F => l[n]?) same
  have minors : cell k.2.cur 243 = cell e.row.2.cur 159 := Option.some.inj (context 11)
  have offset : cell k.2.cur 269 = cell e.row.2.cur 216 := Option.some.inj (context 9)
  rw [index, minors, offset, (shared_at sealed.rows at_).minors] at read
  rw [minors_read sup row sealed, Arrays.readArray, List.getElem?_map]
  refine (congrArg _ read).trans ?_
  exact congrArg some (minor_read sup row sealed mem (List.mem_of_getElem? at'))

/-! ### Flags -/

/-- The block is recursive when the row of some constructor is. -/
theorem recursive_eq (sealed : Seal.Block key params pvs d traces events r es) :
    (block d traces labels r es).recursive =
      (layout d traces rest r es).members.any fun ml => ml.ctors.any (·.recursive) := by
  rw [Bool.eq_iff_iff]
  simp only [block, layout, memberLayout, Member.layout, constructorLayout, List.any_map, List.any_eq_true,
    Function.comp_apply, decide_eq_true_eq, sealed.flags.recursive, Seal.allCtors, List.mem_flatMap]
  constructor
  · rintro ⟨k, ⟨e, mem, inside⟩, on⟩
    exact ⟨e, mem, k, inside, on⟩
  · rintro ⟨e, mem, k, inside, on⟩
    exact ⟨k, ⟨e, mem, inside⟩, on⟩

/-- With several members, large elimination is a positive level. -/
theorem large_eq (level : d.readLevel = Levels.read traces)
    (sealed : Seal.Block key params pvs d traces events r es)
    (several : 2 ≤ (block d traces labels r es).members.length) :
    (block d traces labels r es).large = positive (layout d traces rest r es).blockLevel := by
  have size : es.length ≠ 1 := by simp only [block, List.length_map] at several; omega
  rw [Bool.eq_iff_iff]
  simp only [block, layout, decide_eq_true_eq, sealed.flags.large, size, false_and, or_false, level]

/-! ### Slots -/

/-- The recursor array 77 lists the recursors of the decoded block. -/
theorem recursors_read (sealed : Seal.Block key params pvs d traces events r es) :
    Arrays.readArray d traces (cell r.cur 77) =
      (block d traces labels r es).members.map fun m => .const m.recursor.index [] := by
  rw [sealed.lists.recursor_terms, block, List.map_map]
  rfl

/-- The slot table's tag of an entry. -/
def kindTag : Position → F
  | .former _ => 4
  | .ctor .. => 5
  | .recursor _ => 6

/-- An entry is stored in the slot table: a slot without a value that has the
entry's tag, its universe count and its type, at the last rank `q`. -/
def Stored (d : Decoders) (traces : List (Option Trace)) (events : List Event) (q : F)
    (x : Families.Entry) : Prop :=
  ∃ (s universes type value ax : F) (tail : List F),
    ((7, s :: kindTag x.position :: universes :: type :: value :: 0 :: ax :: q :: tail), (1 : F)) ∈ events ∧
      x.constant.index = d.slot s ∧ x.universes = universes.val ∧ x.constant.type = readExpr d traces type

/-- The universe count 31 of a member's slot is that of the block. -/
theorem universes_val (sup : Support key params pvs heights traces events d)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) :
    (block d traces labels r es).numUniverses = (cell e.row.2.cur 31).val ∧
      (cell e.row.2.cur 31).val < 2 ^ 28 := by
  have store := sup.tele.store
  have view := Arrays.view (b := .level) store.batch store.arrays
    ((sealed.rows.entry at_).1.active.record (bus := 6) (start := 348) (width := 6) (by decide))
  have shifted := (sealed.placed e (List.mem_of_getElem? at_)).facts.shifted
  have length := view.length
  have bound := view.bound
  rw [show cell e.row.2.cur (348 + 1 + 1 + 1 + 1) = cell e.row.2.cur 31 from shifted] at length bound
  refine ⟨?_, bound⟩
  rw [(reads_block sealed at_).numUniverses, sup.levels, ← length]
  simp [Arrays.readLevels]

/-- The universe count 235 of a recursor's slot has one more parameter when the
block has large elimination. -/
theorem recursor_universes (sup : Support key params pvs heights traces events d)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e) :
    (block d traces labels r es).numUniverses + (block d traces labels r es).large.toNat =
      (cell e.row.2.cur 235).val := by
  obtain ⟨count, bound⟩ := universes_val (labels := labels) sup sealed at_
  have facts := (sealed.placed e (List.mem_of_getElem? at_)).facts
  have flag := Member.bit_val facts.large_bit
  have small := Bool.toNat_le (decide (cell e.row.2.cur 124 = 1))
  rw [(reads_block sealed at_).large, ← flag, count, facts.universes, Fin.val_add]
  omega

/-- Every entry of the decoded block is stored at the rank of the seal. -/
theorem stored (sup : Support key params pvs heights traces events d)
    (sealed : Seal.Block key params pvs d traces events r es) {x : Families.Entry}
    (mem : x ∈ (block d traces labels r es).entries) : Stored d traces events (cell r.cur 90) x := by
  have at_entry : ∀ {m : Families.Member} {i : Nat},
      (m, i) ∈ (block d traces labels r es).members.zipIdx →
        ∃ e, es[i]? = some e ∧ m = member d traces labels e := fun mem =>
    entry_of_member (List.mem_zipIdx_iff_getElem?.mp mem)
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, List.mem_append,
    List.mem_map, List.mem_flatMap, Prod.exists] at mem
  rcases mem with (⟨m, i, inside, rfl⟩ | ⟨m, i, inside, z, n, within, rfl⟩) | ⟨m, i, inside, rfl⟩
  · obtain ⟨e, at_, rfl⟩ := at_entry inside
    have placed := sealed.placed e (List.mem_of_getElem? at_)
    have record := (sealed.rows.entry at_).1.active.record (bus := 7) (start := 29) (width := 24) (by decide)
    refine ⟨cell e.row.2.cur 29, cell e.row.2.cur 31, cell e.row.2.cur 32, cell e.row.2.cur 33,
      cell e.row.2.cur 35, L.cols e.row.2.cur 37 16, ?_, rfl,
      (universes_val (labels := labels) sup sealed at_).1, rfl⟩
    rw [← placed.rank, ← placed.facts.former_rank, ← placed.facts.former_value,
      kindTag, ← placed.facts.former]
    exact record
  · obtain ⟨e, at_, rfl⟩ := at_entry inside
    have mem := List.mem_of_getElem? at_
    have at' := List.mem_zipIdx_iff_getElem?.mp within
    simp only [member, List.getElem?_map, Option.map_eq_some_iff] at at'
    obtain ⟨k, at', rfl⟩ := at'
    have owned := sealed.owned e mem k (List.mem_of_getElem? at')
    have record := ((sealed.rows.constructors e mem).row at').1.active.record (bus := 7) (start := 166)
      (width := 24) (by decide)
    refine ⟨cell k.2.cur 166, cell k.2.cur 168, cell k.2.cur 169, cell k.2.cur 170, cell k.2.cur 172,
      L.cols k.2.cur 174 16, ?_, rfl, ?_, rfl⟩
    · rw [← owned.rank, ← owned.facts.rank, ← owned.facts.value, kindTag, ← owned.facts.kind]
      exact record
    · rw [owned.universes]
      exact (universes_val (labels := labels) sup sealed at_).1
  · obtain ⟨e, at_, rfl⟩ := at_entry inside
    have placed := sealed.placed e (List.mem_of_getElem? at_)
    have record := (sealed.rows.entry at_).1.active.record (bus := 7) (start := 233) (width := 24) (by decide)
    refine ⟨cell e.row.2.cur 233, cell e.row.2.cur 235, cell e.row.2.cur 236, cell e.row.2.cur 237,
      cell e.row.2.cur 239, L.cols e.row.2.cur 241 16, ?_, rfl, ?_, rfl⟩
    · rw [← placed.rank, ← placed.facts.recursor_rank, ← placed.facts.recursor_value, kindTag,
        ← placed.facts.recursor]
      exact record
    · exact recursor_universes sup sealed at_

/-! ### The types before the block -/

/-- Every type of the block was formed before the block and mentions none of
its members. The judgments are those below the first rank of the block. -/
theorem formed (sup : Support key params pvs heights traces events d)
    (formation : Tele.checkInventory key = true) (checked : Member.checkInventory key = true)
    (spans : Spans.checkInventory key = true)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 26).val) :
    (∃ u, HasSort Γ (member d traces labels e).former.type u) ∧
      Occurs (member d traces labels e).former.type (blockHeads (block d traces labels r es)) false := by
  have store := sup.tele.store
  have live := active checked store.batch (sealed.rows.entry at_).1
  have parts := formation
  simp only [Tele.checkInventory, Bool.and_eq_true] at parts
  rw [← (shared_at sealed.rows at_).first] at below
  obtain ⟨universes, type, facts⟩ := Tele.formed_of_request sup.tele parts.1.1.1.2 spans sup.levels
    (live.request (bus := 65) (message := [c 22, c 29, c 372, c 76]) (by decide)) below
  refine facts.mutual (reads_block sealed at_).members ?_
  obtain ⟨_, _, _, _, slot⟩ := facts.slot
  obtain ⟨_, balance, ext⟩ := store.batch.balance
  have record := live.record (bus := 7) (start := 29) (width := 24) (by decide)
  have fields := Stores.lookup_agree store.batch.decoded store.batch.stores store.batch.evaluation balance ext
    (by decide : 7 ∈ _) slot record
  exact congrArg (readExpr d traces) (List.cons.inj (List.cons.inj (List.cons.inj fields).2).2).1.symm

end VLean.K.Family.Decoded
