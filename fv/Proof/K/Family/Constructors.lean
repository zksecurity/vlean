import Proof.K.Family.Constructors.Decode
import Proof.K.Judgment.Batch

/-! The direct constructor loop of `adm-direct` and `adm-direct-prop`.

A checked batch supplies the stores and every helper operator of the loop.
From a header of a direct block, the loop recovers the ordered list of its
constructors and the block that they form. That block satisfies the premises
of `FamilyStep.direct` or of `FamilyStep.directRecursive`.

These premises remain outside this file:
* `FieldReads`: the occurrence test, the level order without offsets and the
  annotation strip of a field type, each stated on its unit request;
* the judgments below the first rank of the block in the context before it,
  and those below its last rank in the context with its types;
* the slot assignment is injective on the slots of the block, names are
  determined by their digests, and `AppendsRec` appends `rec` to a name. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families
open Judgment.Application (Store)

/-- The provider inventories that the loop reads in addition to those of the
judgment rules. -/
structure Checks (key : OracleCircuit) : Prop where
  judgments : Judgment.Inventory key
  rows : checkInventory key = true
  names : Names.checkInventory key = true
  opening : checkOpening key = true
  spans : Spans.checkInventory key = true
  slots : Slot.checkInventory key = true
  predicates : Levels.Predicates.checkInventory key = true
  levelParams : Nested.HeaderRest.checkLevelParams key = true
  apps : Judgment.Quotient.checkApps key = true
  reverse : Nested.ArrayOps.checkReverse key = true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {refs : References} {log : J0.Log} {ann : Nat → Option Nat}
  {K : Key} {q first nu ty recTy : F} {name recName : List F} {large : Bool} {u : Level}
  {items : List Item} {nameOf : List F → ConLeche.Name}

theorem Checks.setting (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (facts : Judgment.StoreFacts d refs log traces events) :
    Setting key params pvs heights traces events d :=
  ⟨⟨batch, checks.judgments.expressions, checks.judgments.arrays, facts.agrees⟩, checks.rows,
    checks.judgments.get, checks.judgments.levels, checks.levelParams, checks.predicates, checks.spans,
    facts.level, facts.levels⟩

theorem Checks.operators (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (facts : Judgment.StoreFacts d refs log traces events) : Operators key traces events d := by
  have inv := checks.judgments
  have store : Store key params pvs heights traces events d :=
    ⟨batch, inv.expressions, inv.arrays, facts.agrees⟩
  have same : Arrays.withLevels d traces = d := by
    unfold Arrays.withLevels
    rw [← facts.level, ← facts.levels]
  refine ⟨checks.opening, Abstraction.readsAbs store inv.abs, Judgment.inst_of_batch inv batch facts.agrees,
    ?_, Judgment.Quotient.readsApps store checks.apps, Judgment.Stuck.readsConcat store inv.concat,
    Nested.ArrayOps.reverseReads store checks.reverse inv.concat⟩
  have maxes : LevelNorm.Maxes traces events :=
    fun sent => LevelMax.readsLMaxS (d := Arrays.withLevels d traces) batch inv.levels inv.levelMax rfl sent
  have op : Judgment.Constants.ReadsLInstS (Arrays.withLevels d traces) traces events :=
    LevelSubstitution.readsLInstS (d := d) (same.symm ▸ store) inv.substitution maxes
      (LevelMax.readsLIMaxS_withLevels batch inv.levels inv.levelMax d)
  rwa [same] at op

theorem Checks.shift (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (facts : Judgment.StoreFacts d refs log traces events) :
    Judgment.Projection.ReadsLInst d traces events :=
  Judgment.Projection.readsLInst ⟨batch, checks.judgments.expressions, checks.judgments.arrays, facts.agrees⟩
    (Bool.and_eq_true_iff.mp checks.judgments.projection).2 checks.judgments.levels facts.level
    (by rw [facts.level, facts.levels]; exact fun _ => rfl)

/-- The type of a looked up slot is closed under its universe count. -/
theorem SlotAt.closed (store : Store key params pvs heights traces events d)
    (checked : Slot.checkInventory key = true) {id kind nu ty hasValue rank : F} {name : List F}
    (slot : SlotAt events id kind nu ty hasValue rank name) : Closed nu.val (readExpr d traces ty) := by
  obtain ⟨_, _, _, _, sent⟩ := slot
  obtain ⟨_, balance, external⟩ := store.batch.balance
  obtain ⟨_, _, _, _, _, _, _, _, node, lbr0, fvb0, slack⟩ := (Slot.closure_of_lookup
    (Generated.decodeCheckedKernel_iff.mp store.batch.decoded).1 checked store.batch.evaluation balance
    external store.batch.bounds sent).1
  obtain ⟨lbr, fvb, lpb, small⟩ := store.batch.unit_attributes store.expressions store.agrees node
  refine ⟨by rw [fvb, fvb0]; rfl, by rw [lbr, lbr0]; rfl, ?_⟩
  rw [lpb]
  exact Slot.le_of_slack small slack

/-- The slots of the block in the order of its entries. -/
def slots (K : Key) (items : List Item) : List F := K.former :: items.map (·.slot) ++ [K.recursor]

/-- The name digests of the block in the order of its entries. -/
def digests (name recName : List F) (items : List Item) : List (List F) :=
  name :: items.map (·.name) ++ [recName]

theorem entries_eq (isK : Bool) :
    (block d traces nameOf K nu ty recTy name recName large isK items).entries =
      ⟨constant d traces nameOf K.former ty name, .former 0, nu.val⟩ ::
        (items.map (constructor d traces nameOf)).zipIdx.map
          (fun (x, i) => ⟨x.toConstant, .ctor 0 i, nu.val⟩) ++
        [⟨constant d traces nameOf K.recursor recTy recName, .recursor 0, nu.val + large.toNat⟩] := by
  simp [Block.entries, Block.formers, Block.constructors, Block.recursors, block, member]

/-- A column of the entries that depends on the constants only. -/
theorem entries_map {α : Type} (f : Constant → α) (isK : Bool) :
    (block d traces nameOf K nu ty recTy name recName large isK items).entries.map (f ·.constant) =
      f (constant d traces nameOf K.former ty name) ::
        items.map (fun x => f (constant d traces nameOf x.slot x.ty x.name)) ++
        [f (constant d traces nameOf K.recursor recTy recName)] := by
  rw [entries_eq]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, Function.comp_def]
  rw [show (fun x : Constructor × Nat => f x.1.toConstant) = (f ·.toConstant) ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst, List.map_map]
  rfl

/-- The slots of a decoded block are distinct: the kinds separate the former
and the recursor from the constructors, and names separate these. -/
theorem slots_nodup (set : Setting key params pvs heights traces events d)
    (names : Names.checkInventory key = true)
    (H : Header traces events d K q first nu ty recTy name recName large u) {rules : F}
    (whole : Whole traces events d K q first nu recTy rules name recName large items) :
    (slots K items).Nodup := by
  obtain ⟨_, recSlot, _⟩ := H.recursor
  have kinds {x : Item} (mem : x ∈ items) : x.slot ≠ K.former ∧ x.slot ≠ K.recursor := by
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
    have good := (whole.good j x found).slot
    constructor <;> intro same <;> rw [same] at good
    · exact absurd (good.agree set.store H.former).1 (by decide)
    · exact absurd (good.agree set.store recSlot).1 (by decide)
  have ends : K.former ≠ K.recursor := by
    intro same
    have former := H.former
    rw [same] at former
    exact absurd (former.agree set.store recSlot).1 (by decide)
  simp only [slots, List.cons_append, List.nodup_cons, List.mem_append, List.mem_map, List.mem_singleton,
    List.nodup_append, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_self, true_and, not_or]
  refine ⟨⟨fun ⟨x, mem, same⟩ => (kinds mem).1 same, ends⟩, (whole.slots_nodup set names).2, ?_⟩
  rintro _ ⟨x, mem, rfl⟩ _ rfl
  exact (kinds mem).2

/-- The reading of name digests that the block needs: distinct digests name
distinct declarations, and the request of the header appends `rec`. -/
structure NameReads (params : Array F) (events : List Event) (nameOf : List F → ConLeche.Name)
    (used : List (List F)) : Prop where
  injective : ∀ x ∈ used, ∀ y ∈ used, nameOf x = nameOf y → x = y
  suffix : ∀ {x out : List F}, AppendsRec params events x out → nameOf out = .str (nameOf x) "rec"

theorem digests_nodup (set : Setting key params pvs heights traces events d)
    (names : Names.checkInventory key = true) {rules : F}
    (whole : Whole traces events d K q first nu recTy rules name recName large items)
    (ends : name ≠ recName) : (digests name recName items).Nodup := by
  have kinds {x : Item} (mem : x ∈ items) : x.name ≠ name ∧ x.name ≠ recName := by
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨(whole.good j x found).former, (whole.good j x found).recursor⟩
  simp only [digests, List.cons_append, List.nodup_cons, List.mem_append, List.mem_map, List.mem_singleton,
    List.nodup_append, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_self, true_and, not_or]
  refine ⟨⟨fun ⟨x, mem, same⟩ => (kinds mem).1 same, ends⟩, (whole.slots_nodup set names).1, ?_⟩
  rintro _ ⟨x, mem, rfl⟩ _ rfl
  exact (kinds mem).2

theorem nodup_map {α β : Type} {f : α → β} {xs : List α} (nodup : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction nodup with
  | nil => simp
  | cons apart _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨fun y mem same => apart y mem (inj _ (by simp) y (by simp [mem]) same.symm),
      ih fun x hx y hy => inj x (by simp [hx]) y (by simp [hy])⟩

/-- Every declared type of the decoded block is closed. -/
theorem types_closed (set : Setting key params pvs heights traces events d)
    (checked : Slot.checkInventory key = true)
    (H : Header traces events d K q first nu ty recTy name recName large u) {rules : F}
    (whole : Whole traces events d K q first nu recTy rules name recName large items) (isK : Bool) :
    ∀ e ∈ (block d traces nameOf K nu ty recTy name recName large isK items).entries,
      Closed e.universes e.constant.type := by
  obtain ⟨_, recSlot, arity⟩ := H.recursor
  rw [entries_eq]
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false]
  rintro _ (rfl | ⟨⟨y, i⟩, mem, rfl⟩ | rfl)
  · exact H.former.closed set.store checked
  · obtain ⟨x, inside, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx mem)
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp inside
    exact (whole.good j x found).slot.closed set.store checked
  · rw [← arity]
    exact recSlot.closed set.store checked

/-- What a direct block decodes to: its header and the ordered constructors of
its loop, with the K flag `k` that the header row computes. -/
structure Decoded (params : Array F) (traces : List (Option Trace)) (events : List Event) (d : Decoders) (K : Key)
    (q first nu ty recTy rules k flag : F) (name recName : List F) (large : Bool) (u : Level)
    (items : List Item) : Prop where
  header : Header traces events d K q first nu ty recTy name recName large u
  whole : Whole traces events d K q first nu recTy rules name recName large items
  closing : ∃ result, Closing traces events d K k rules result flag large
  flag : flag = if items.any (·.recursive) then 1 else 0
  suffix : AppendsRec params events name recName

/-- **The decoded constructor list.** A header of a direct block recovers its
constructors from the rows of the loop. -/
theorem BlockAt.decoded (set : Setting key params pvs heights traces events d)
    (at_ : BlockAt params traces events d K q first) :
    ∃ nu ty recTy rules k flag name recName large u items,
      Decoded params traces events d K q first nu ty recTy rules k flag name recName large u items := by
  obtain ⟨nu, ty, recTy, name, recName, large, u, k, rules, result, flag, H, close, suffix⟩ := at_
  obtain ⟨items, whole, flags⟩ := whole_of_closing set H close
  exact ⟨nu, ty, recTy, rules, k, flag, name, recName, large, u, items, H, whole, ⟨_, close⟩, flags, suffix⟩

/-- `adm-direct`: the block of a live row, at the slots 8 and 48, the
constructor array 32, the first rank 39 and the last rank 97. -/
theorem decoded_of_direct (set : Setting key params pvs heights traces events d) {r : Frame}
    (live : Judgment.Normal.Active params events admDirect r) :
    ∃ nu ty recTy rules k flag name recName large u items,
      Decoded params traces events d ⟨cell r.cur 8, cell r.cur 48, cell r.cur 32, cell r.cur 42,
        cell r.cur 72, cell r.cur 121, 0⟩ (cell r.cur 97) (cell r.cur 39)
        nu ty recTy rules k flag name recName large u items :=
  (block_of_direct set live).decoded set

/-- `adm-direct-prop`: the block of a live row, at the same columns but for
the major premise. -/
theorem decoded_of_prop (set : Setting key params pvs heights traces events d) {r : Frame}
    (live : Judgment.Normal.Active params events admProp r) :
    ∃ nu ty recTy rules k flag name recName large u items,
      Decoded params traces events d ⟨cell r.cur 8, cell r.cur 48, cell r.cur 32, cell r.cur 42,
        cell r.cur 72, cell r.cur 123, 1⟩ (cell r.cur 97) (cell r.cur 39)
        nu ty recTy rules k flag name recName large u items :=
  (block_of_prop set live).decoded set

/-- The same block from any request for its header. -/
theorem decoded_of_request (set : Setting key params pvs heights traces events d) {chain : List F}
    (sent : ((52, K.fields ++ [q, first] ++ chain), (1 : F)) ∈ events) :
    ∃ nu ty recTy rules k flag name recName large u items,
      Decoded params traces events d K q first nu ty recTy rules k flag name recName large u items :=
  (block_of_request set sent).decoded set

/-- Either family of the direct rules, by whether a constructor is recursive. -/
def Direct (roles : Roles) (ann : Nat → Option Nat) (before : Context) (b : Block) (m : Member) : Prop :=
  (b.recursive = false ∧ DirectMember roles ann before b m) ∨
    (b.recursive = true ∧ DirectRecursiveMember roles ann before b m)

/-- **The direct member of a checked batch.** The decoded block satisfies the
member premises of the direct rules. -/
theorem Decoded.direct (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (facts : Judgment.StoreFacts d refs log traces events) (reads : FieldReads traces events d ann)
    {rules k flag : F}
    (decoded : Decoded params traces events d K q first nu ty recTy rules k flag name recName large u items)
    {before : Context} {roles : Roles}
    (early : Point.Below key params pvs traces events (d.reading traces) before first.val)
    (below : let b := block d traces nameOf K nu ty recTy name recName large (k == 1) items
      Point.Below key params pvs traces events (d.reading traces) (withTypes before b roles b.entries) q.val) :
    Direct roles ann before (block d traces nameOf K nu ty recTy name recName large (k == 1) items)
      (member d traces nameOf K ty recTy name recName (k == 1) items) := by
  obtain ⟨H, whole, ⟨_, close⟩, final, _⟩ := decoded
  have set := checks.setting batch facts
  have ops := checks.operators batch facts
  have shift : Judgment.Projection.ReadsLInst d traces events := checks.shift batch facts
  have routing := Judgment.Routing.of_batch batch checks.judgments.judgments checks.judgments.ranks
  cases loops : items.any (·.recursive)
  · exact .inl ⟨loops, directMember set ops reads shift routing H close whole final loops early below⟩
  · exact .inr ⟨loops, directRecursiveMember set ops reads shift routing H close whole final loops early below⟩

/-- **The family step of a direct block.** The decoded block is
admitted by `FamilyStep.direct` or `FamilyStep.directRecursive`. -/
theorem Decoded.familyStep (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (facts : Judgment.StoreFacts d refs log traces events) (reads : FieldReads traces events d ann)
    {rules k flag : F}
    (decoded : Decoded params traces events d K q first nu ty recTy rules k flag name recName large u items)
    (distinct : ∀ i ∈ slots K items, ∀ j ∈ slots K items, d.slot i = d.slot j → i = j)
    (named : NameReads params events nameOf (digests name recName items))
    {before : Context} {roles : Roles}
    (b : Block) (shape : b = block d traces nameOf K nu ty recTy name recName large (k == 1) items)
    (early : Point.Below key params pvs traces events (d.reading traces) (withColumns before b roles) first.val)
    (below : Point.Below key params pvs traces events (d.reading traces)
      (withTypes (withColumns before b roles) b roles b.entries) q.val) :
    FamilyStep roles ann before b (published roles before b) := by
  subst shape
  have set := checks.setting batch facts
  have suffix := named.suffix decoded.suffix
  have ends : name ≠ recName := by
    intro same
    rw [← same] at suffix
    have := congrArg sizeOf suffix
    simp only [ConLeche.Name.str.sizeOf_spec] at this
    omega
  have indexNames : ((block d traces nameOf K nu ty recTy name recName large (k == 1) items).entries.map
      (·.constant.index)).Nodup := by
    have nodup := nodup_map (slots_nodup set checks.names decoded.header decoded.whole) distinct
    rw [entries_map (·.index)]
    simpa [slots, constant, Function.comp_def] using nodup
  have declNames : ((block d traces nameOf K nu ty recTy name recName large (k == 1) items).entries.map
      (·.constant.name)).Nodup := by
    have nodup := nodup_map (digests_nodup set checks.names decoded.whole ends) named.injective
    rw [entries_map (·.name)]
    simpa [digests, constant, Function.comp_def] using nodup
  have types := types_closed (nameOf := nameOf) set checks.slots decoded.header decoded.whole (k == 1)
  rcases decoded.direct checks batch facts reads early below with ⟨_, family⟩ | ⟨_, family⟩
  · exact .direct _ family indexNames declNames suffix types
  · exact .directRecursive _ family indexNames declNames suffix types

end VLean.K.Family.Constructors
