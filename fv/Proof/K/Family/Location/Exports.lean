import Proof.K.Family.Location.Rows

/-! The exports of AIR 212 name entries of the decoded block.

An export row satisfies the constraints of its rule and has made the requests
of the rule, but it need not be a row that the seal lists: a constructor row
answers lookups, so another row can admit the same constructor. The request for
the context of the block or of the member finds the seal. The arrays of the
block then give the same slot as the listed row, because one array has one
entry at each index and one constant has one slot. -/

set_option autoImplicit false
namespace VLean.K.Family.Location
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open ExportCore (Route ActiveRow routes)
open GroupedExport (Declared checkInterfaces)
open Core.Admission (Declaration)
open Judgment.Normal (Active record)
open Judgment.Application (Store)
open LevelNorm (eq)
open Nested.Formation (ReadsAddresses)
open Nested.Publication (record_agree)
open Decoded (block member constructor shared_at reads_block member_at)
open Seal (Row valuesAt memberContext sealContext familyContext ctorContext ids_at buses)
open private content_check from Proof.K.Family.Seal.Rows

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r t : Frame} {d : Decoders} {slot : Digest → Nat} {es : List Seal.Entry} {j : Nat}
  {a : Air} {out : List Event} {route : Route}

/-! ### The slots of the block -/

/-- The slots of the types, of the constructors and of the recursors. -/
def slots (es : List Seal.Entry) : List F :=
  (es.map fun e => cell e.row.2.cur 29) ++
    (es.flatMap fun e => e.ctors.map fun x => cell x.2.cur 166) ++
      es.map fun e => cell e.row.2.cur 233

theorem former_mem {e : Seal.Entry} (mem : e ∈ es) : cell e.row.2.cur 29 ∈ slots es :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mem))

theorem recursor_mem {e : Seal.Entry} (mem : e ∈ es) : cell e.row.2.cur 233 ∈ slots es :=
  List.mem_append_right _ (List.mem_map_of_mem mem)

theorem ctor_mem {e : Seal.Entry} (mem : e ∈ es) {x : Nat × Frame} (inside : x ∈ e.ctors) :
    cell x.2.cur 166 ∈ slots es :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, mem, List.mem_map_of_mem inside⟩))

/-! ### The entry at a slot -/

/-- The universe count of the block is the one in the slot of each member. -/
theorem former_universes (store : Store key params pvs heights traces events d)
    (levels : d.readLevels = Arrays.readLevels traces) (sealed : Seal.Block key params pvs d traces events r es)
    (labels : Nat → ConLeche.Name) {i : Nat} {e : Seal.Entry} (at_ : es[i]? = some e) :
    (block d traces labels r es).numUniverses = (cell e.row.2.cur 31).val ∧
      (cell e.row.2.cur 31).val < 2 ^ 28 := by
  have view := Arrays.view (b := .level) store.batch store.arrays
    ((sealed.rows.entry at_).1.active.record (bus := 6) (start := 348) (width := 6) (by decide))
  have shifted := (sealed.placed e (List.mem_of_getElem? at_)).facts.shifted
  have length := view.length
  have bound := view.bound
  rw [show cell e.row.2.cur (348 + 1 + 1 + 1 + 1) = cell e.row.2.cur 31 from shifted] at length bound
  refine ⟨?_, bound⟩
  rw [(reads_block sealed at_).numUniverses, levels, ← length]
  simp [Arrays.readLevels]

/-- The recursor has one more universe if the block has large elimination. -/
theorem recursor_universes (store : Store key params pvs heights traces events d)
    (levels : d.readLevels = Arrays.readLevels traces) (sealed : Seal.Block key params pvs d traces events r es)
    (labels : Nat → ConLeche.Name) {i : Nat} {e : Seal.Entry} (at_ : es[i]? = some e) :
    (block d traces labels r es).numUniverses + (block d traces labels r es).large.toNat =
      (cell e.row.2.cur 235).val := by
  obtain ⟨count, bound⟩ := former_universes store levels sealed labels at_
  have facts := (sealed.placed e (List.mem_of_getElem? at_)).facts
  rw [count, (reads_block sealed at_).large, facts.universes, Fin.val_add]
  have mod : ∀ n < 2 ^ 28 + 2, n % 2013265921 = n := fun n lt => Nat.mod_eq_of_lt (by omega)
  rcases facts.large_bit with bit | bit <;> rw [bit]
  · exact (mod _ (by simp; omega)).symm
  · exact (mod _ (by simp; omega)).symm

/-- Any record at a slot of the block gives the arity, the type and the last
rank of an entry with the index of this slot. -/
theorem entry_of_slot (store : Store key params pvs heights traces events d)
    (levels : d.readLevels = Arrays.readLevels traces) (sealed : Seal.Block key params pvs d traces events r es)
    (labels : Nat → ConLeche.Name) {id kind arity ty value hasValue ax last : F} {tail : List F}
    (inside : id ∈ slots es) (read : ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail),
      (1 : F)) ∈ events) :
    last = cell r.cur 90 ∧ ∃ x ∈ (block d traces labels r es).entries, x.constant.index = d.slot id ∧
      x.universes = arity.val ∧ x.constant.type = readExpr d traces ty := by
  have agree {start : Nat} {f : Frame} (sent : ((7, L.cols f.cur start 24), (1 : F)) ∈ events)
      (same : cell f.cur start = id) :
      arity = cell f.cur (start + 2) ∧ ty = cell f.cur (start + 3) ∧ last = cell f.cur (start + 7) := by
    subst same
    have fields := record_agree store.batch (by decide) read sent
    have field (n : Nat) := congrArg (fun l : List F => l[n]?) fields
    exact ⟨Option.some.inj (field 1), Option.some.inj (field 2), Option.some.inj (field 6)⟩
  have listed {i : Nat} {e : Seal.Entry} (at_ : es[i]? = some e) :
      (member d traces labels e, i) ∈ (block d traces labels r es).members.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (member_at at_)
  simp only [slots, List.mem_append, List.mem_map, List.mem_flatMap] at inside
  rcases inside with (⟨e, mem, same⟩ | ⟨e, mem, x, inside, same⟩) | ⟨e, mem, same⟩
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    have placed := sealed.placed e mem
    obtain ⟨rfl, rfl, rfl⟩ := agree ((sealed.rows.entry at_).1.active.record (bus := 7) (start := 29)
      (width := 24) (by decide)) same
    subst same
    exact ⟨placed.facts.former_rank.trans placed.rank,
      ⟨(member d traces labels e).former, .former i, (block d traces labels r es).numUniverses⟩,
      List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(member d traces labels e, i), listed at_, rfl⟩)), rfl,
      (former_universes store levels sealed labels at_).1, rfl⟩
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, at'⟩ := List.mem_iff_getElem?.mp inside
    have owned := sealed.owned e mem x inside
    obtain ⟨rfl, rfl, rfl⟩ := agree (((sealed.rows.constructors e mem).row at').1.active.record (bus := 7)
      (start := 166) (width := 24) (by decide)) same
    subst same
    have found : (constructor d traces labels x.2, n) ∈ (member d traces labels e).ctors.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [member, at'])
    exact ⟨owned.facts.rank.trans owned.rank, ⟨(constructor d traces labels x.2).toConstant, .ctor i n,
      (block d traces labels r es).numUniverses⟩, List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(member d traces labels e, i), listed at_,
        List.mem_map.mpr ⟨(constructor d traces labels x.2, n), found, rfl⟩⟩)), rfl,
      (former_universes store levels sealed labels at_).1.trans (congrArg Fin.val owned.universes.symm), rfl⟩
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    have placed := sealed.placed e mem
    obtain ⟨rfl, rfl, rfl⟩ := agree ((sealed.rows.entry at_).1.active.record (bus := 7) (start := 233)
      (width := 24) (by decide)) same
    subst same
    exact ⟨placed.facts.recursor_rank.trans placed.rank, ⟨(member d traces labels e).recursor, .recursor i,
      (block d traces labels r es).numUniverses + (block d traces labels r es).large.toNat⟩, List.mem_append_right _
      (List.mem_map.mpr ⟨(member d traces labels e, i), listed at_, rfl⟩), rfl,
      recursor_universes store levels sealed labels at_, rfl⟩

/-- A history that contains the decoded block declares each of its slots, with
the arity and the type of any record at the slot. -/
theorem declared_of_slot (store : Store key params pvs heights traces events d)
    (levels : d.readLevels = Arrays.readLevels traces) (sealed : Seal.Block key params pvs d traces events r es)
    {labels : Nat → ConLeche.Name} {ds : List Declaration}
    (issued : Declaration.family (block d traces labels r es) ∈ ds)
    {id kind arity ty value hasValue ax last : F} {tail : List F}
    (inside : id ∈ slots es) (read : ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail),
      (1 : F)) ∈ events) : Declared ds (d.slot id) arity.val (readExpr d traces ty) := by
  obtain ⟨_, x, mem, index, count, type⟩ := entry_of_slot store levels sealed labels inside read
  exact .family _ x issued mem index count type

/-! ### Rows that the seal does not list -/

/-- Two rows with the same constant at an entry have the same slot. -/
private theorem target_eq (batch : Batch key params pvs heights traces events) {m m' : LevelNorm.Member}
    {f f' : Frame} (h : Active params events m f) (h' : Active params events m' f') {start target : Nat}
    (read : record m.selector 3 start 9 ∈ m.reads) (read' : record m'.selector 3 start 9 ∈ m'.reads)
    (at_ : eq m.selector (start + 2) (c target) ∈ m.zeros)
    (at' : eq m'.selector (start + 2) (c target) ∈ m'.zeros)
    (same : cell f.cur start = cell f'.cur start) : cell f.cur target = cell f'.cur target := by
  have fields := record_agree batch (by decide) (h.expr read).fields (same ▸ (h'.expr read').fields)
  simp only [List.cons.injEq] at fields
  exact (h.column at_).symm.trans (fields.2.1.trans (h'.column at'))

/-- The seal whose context a live member row requests. -/
theorem seal_of_active_member (batch : Batch key params pvs heights traces events)
    (checked : Seal.checkInventory key = true) (live : Active params events Seal.member t) :
    ∃ j r, Row key params pvs traces events Seal.group j r ∧
      valuesAt t memberContext = valuesAt r sealContext := by
  have sent := live.request (bus := 72) (message := memberContext.map c ++ [c 434]) (by decide)
  obtain ⟨m, among, j, r, row, msg⟩ :=
    Seal.row_of_request batch checked (members := [Seal.group]) (by simp [buses]) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  refine ⟨j, r, row, ?_⟩
  simp only [Seal.group, List.map_append, List.map_map] at msg
  exact (List.append_inj msg rfl).1.symm

/-- A live member row with the context of the seal has the slots of the listed
row at its index. -/
theorem member_listed (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (sealed : Seal.Block key params pvs d traces events r es)
    (live : Active params events Seal.member t) (same : valuesAt t memberContext = valuesAt r sealContext) :
    ∃ e, es[(cell t.cur 89).val]? = some e ∧ cell t.cur 29 = cell e.row.2.cur 29 ∧
      cell t.cur 233 = cell e.row.2.cur 233 := by
  have shared := Decoded.shared same
  have former := ids_at store get live (arr := 22) (x := 101) (i := c 89) (by decide)
  have recursor := ids_at store get live (arr := 296) (x := 303) (i := c 89) (by decide)
  rw [shared.types, sealed.lists.formers, List.getElem?_map, Option.map_eq_some_iff] at former
  rw [shared.recursors, sealed.lists.recursors, List.getElem?_map, Option.map_eq_some_iff] at recursor
  obtain ⟨e, at_, first⟩ := former
  obtain ⟨e', at', second⟩ := recursor
  obtain rfl := Option.some.inj (at_.symm.trans at')
  have own := (sealed.rows.entry at_).1.active
  exact ⟨e, at_, target_eq store.batch live own (start := 101) (by decide) (by decide) (by decide) (by decide)
    first.symm, target_eq store.batch live own (start := 303) (by decide) (by decide) (by decide) (by decide)
    second.symm⟩

/-- The seal of the member whose context a live constructor row requests. The
row has the slot of the constructor that the seal lists at its indices. For a
row with a place in the trace this is `Seal.Rows.ctor_listed`. -/
theorem ctor_listed_of_active (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (checked : Seal.checkInventory key = true)
    (live : Active params events Seal.ctor t) :
    ∃ j r, Row key params pvs traces events Seal.group j r ∧ cell t.cur 424 = cell r.cur 90 ∧
      ∀ {es}, Seal.Block key params pvs d traces events r es →
        ∃ e x, es[(cell t.cur 148).val]? = some e ∧ e.ctors[(cell t.cur 163).val]? = some x ∧
          cell t.cur 166 = cell x.2.cur 166 := by
  have sent := live.request (bus := 70) (message := ctorContext.map c) (by decide)
  obtain ⟨m, among, i, f, row, msg⟩ :=
    Seal.row_of_request store.batch checked (members := [Seal.member]) (by simp [buses]) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  have same : valuesAt f familyContext = valuesAt t ctorContext := msg
  have rank : cell f.cur 372 = cell t.cur 424 := Option.some.inj (congrArg (fun l : List F => l[21]?) same)
  have index : cell f.cur 89 = cell t.cur 148 := Option.some.inj (congrArg (fun l : List F => l[8]?) same)
  have array : cell f.cur 62 = cell t.cur 96 := Option.some.inj (congrArg (fun l : List F => l[10]?) same)
  obtain ⟨j, r, seal_, outer⟩ := Seal.seal_of_member store.batch checked row
  have shared := (Decoded.shared outer).rank
  refine ⟨j, r, seal_, rank.symm.trans shared, fun {es} sealed => ?_⟩
  obtain ⟨e, at_, own⟩ := sealed.member_listed row shared
  obtain rfl : e.row.2 = f := congrArg Prod.snd own
  have mem := List.mem_of_getElem? at_
  have entry := ids_at store get live (arr := 96) (x := 87) (i := c 163) (by decide)
  rw [← array, sealed.lists.ctors e mem, List.getElem?_map, Option.map_eq_some_iff] at entry
  obtain ⟨x, at', entry⟩ := entry
  exact ⟨e, x, index ▸ at_, at', target_eq store.batch live ((sealed.rows.constructors e mem).row at').1.active
    (start := 87) (by decide) (by decide) (by decide) (by decide) entry.symm⟩

/-! ### The export rows -/

/-- An active row of AIR 212 has the constraints and requests of its rule. -/
private theorem active_of_route (batch : Batch key params pvs heights traces events)
    (checked : Seal.checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params t out events) {m : LevelNorm.Member} (listed : m ∈ Seal.rows)
    (air : route.air = m.air) (gate : route.gateCol = m.selector) : Active params events m t := by
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp batch.decoded).1).2
  obtain ⟨i, pos⟩ := List.getElem?_of_mem airMem
  have id := (HeightLimit.covers_at cover pos).1.symm.trans (active.airId.trans air)
  rw [id] at pos
  have content := content_check checked listed
  simp only [pos, Option.any_some, Seal.contains, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at content
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := content
  exact ⟨gate ▸ active.live, fun mem => (row_total active.accepted).1 _ (zeros _ mem),
    fun mem => active.included _ (L.row_emit active.accepted (reads _ mem)),
    fun mem on => (Range.split_of_row batch.bounds active.accepted active.included (splits _ mem) on).2⟩

/-- Any record at the slot of an export has the fields of a slot record. -/
theorem record_of_export (batch : Batch key params pvs heights traces events)
    (checked : Seal.checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params t out events) (air : route.air = 212) {kind arity ty : F} {rest : List F}
    (read : ((7, cell t.cur route.occurrence :: kind :: arity :: ty :: rest), (1 : F)) ∈ events) :
    ∃ value hasValue ax last tail, rest = value :: hasValue :: ax :: last :: tail := by
  have shape {start : Nat} (sent : ((7, L.cols t.cur start 24), (1 : F)) ∈ events)
      (same : cell t.cur route.occurrence = cell t.cur start) :
      ∃ value hasValue ax last tail, rest = value :: hasValue :: ax :: last :: tail := by
    rw [same] at read
    have fields := record_agree batch (by decide) read sent
    exact ⟨_, _, _, _, _, congrArg (List.drop 3) fields⟩
  rcases route_cases active.listed air with rfl | rfl | rfl
  · exact shape ((active_of_route batch checked airMem active (m := Seal.member) (by simp [Seal.rows]) rfl
      rfl).record (bus := 7) (start := 29) (width := 24) (by decide)) rfl
  · exact shape ((active_of_route batch checked airMem active (m := Seal.member) (by simp [Seal.rows]) rfl
      rfl).record (bus := 7) (start := 233) (width := 24) (by decide)) rfl
  · exact shape ((active_of_route batch checked airMem active (m := Seal.ctor) (by simp [Seal.rows]) rfl
      rfl).record (bus := 7) (start := 166) (width := 24) (by decide)) rfl

/-- **Each export of AIR 212 names a slot of a sealed block.** The row need not
be in the lists of the seal. -/
theorem slot_of_export (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (checked : Seal.checkInventory key = true)
    (airMem : a ∈ key.circuit.airs) (active : ActiveRow route a params t out events) (air : route.air = 212) :
    ∃ j r, Row key params pvs traces events Seal.group j r ∧
      ∀ {es}, Seal.Block key params pvs d traces events r es → cell t.cur route.occurrence ∈ slots es := by
  rcases route_cases active.listed air with rfl | rfl | rfl
  · have live := active_of_route store.batch checked airMem active (m := Seal.member) (by simp [Seal.rows]) rfl rfl
    obtain ⟨j, r, row, same⟩ := seal_of_active_member store.batch checked live
    refine ⟨j, r, row, fun {es} sealed => ?_⟩
    obtain ⟨e, at_, former, _⟩ := member_listed store get sealed live same
    exact former ▸ former_mem (List.mem_of_getElem? at_)
  · have live := active_of_route store.batch checked airMem active (m := Seal.member) (by simp [Seal.rows]) rfl rfl
    obtain ⟨j, r, row, same⟩ := seal_of_active_member store.batch checked live
    refine ⟨j, r, row, fun {es} sealed => ?_⟩
    obtain ⟨e, at_, _, recursor⟩ := member_listed store get sealed live same
    exact recursor ▸ recursor_mem (List.mem_of_getElem? at_)
  · have live := active_of_route store.batch checked airMem active (m := Seal.ctor) (by simp [Seal.rows]) rfl rfl
    obtain ⟨j, r, row, _, listed⟩ := ctor_listed_of_active store get checked live
    refine ⟨j, r, row, fun {es} sealed => ?_⟩
    obtain ⟨e, x, at_, at', same⟩ := listed sealed
    exact same ▸ ctor_mem (List.mem_of_getElem? at_) (List.mem_of_getElem? at')

/-- The same with the last rank of the exported slot, which is the rank of the
seal. -/
theorem seal_of_export (store : Store key params pvs heights traces events d)
    (levels : d.readLevels = Arrays.readLevels traces) (get : Arrays.checkGet key = true)
    (level : Levels.checkAir key = true) (checked : Seal.checkInventory key = true)
    (airMem : a ∈ key.circuit.airs) (active : ActiveRow route a params t out events) (air : route.air = 212)
    {kind arity ty value hasValue ax last : F} {tail : List F}
    (read : ((7, cell t.cur route.occurrence :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail),
      (1 : F)) ∈ events) :
    ∃ j r, Row key params pvs traces events Seal.group j r ∧ last = cell r.cur 90 ∧
      ∀ {es}, Seal.Block key params pvs d traces events r es → cell t.cur route.occurrence ∈ slots es := by
  obtain ⟨j, r, row, inside⟩ := slot_of_export store get checked airMem active air
  obtain ⟨es, sealed⟩ := Seal.block_of_seal store checked get level levels row
  exact ⟨j, r, row, (entry_of_slot store levels sealed (fun _ => .anonymous) (inside sealed) read).1, inside⟩

/-- **The declaration of an export.** Take the seal at the last rank of the
exported slot. A history that contains the decoded block of this seal declares
the exported address with the arity and the type of any record at the slot. -/
theorem declared_of_export (store : Store key params pvs heights traces events d)
    (levels : d.readLevels = Arrays.readLevels traces) (get : Arrays.checkGet key = true)
    (level : Levels.checkAir key = true) (checked : Seal.checkInventory key = true)
    (interfaces : checkInterfaces key = true) (reads : ReadsAddresses events traces d slot)
    (airMem : a ∈ key.circuit.airs) (active : ActiveRow route a params t out events) (air : route.air = 212)
    {kind arity ty value hasValue ax last : F} {tail : List F}
    (read : ((7, cell t.cur route.occurrence :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail),
      (1 : F)) ∈ events)
    (row : Row key params pvs traces events Seal.group j r) (rank : last = cell r.cur 90)
    (sealed : Seal.Block key params pvs d traces events r es) {labels : Nat → ConLeche.Name}
    {ds : List Declaration} (issued : Declaration.family (block d traces labels r es) ∈ ds) :
    Declared ds (slot (route.entry params t).address) arity.val (readExpr d traces ty) := by
  obtain ⟨j', r', row', rank', inside⟩ := seal_of_export store levels get level checked airMem active air read
  obtain ⟨_, rfl⟩ := Seal.seal_unique store.batch checked row' row (rank'.symm.trans rank)
  rw [← address_of_active store.batch interfaces airMem active air, ← reads read]
  exact declared_of_slot store levels sealed issued (inside sealed) read

end VLean.K.Family.Location
