import Proof.K.History.Direct.Names
import Proof.K.History.Direct.Roles
import Proof.K.Family.DirectBatch
import Proof.K.Family.LevelExports
import Proof.K.History.Backing
import Proof.K.History.Ordered

/-! The decoded block of an export of AIR 213 or 214. A row of the empty rule
is its own block. Every other row names the header of a direct block, in a
positive sort or in `Prop`, and the constructor loop of this header gives the
constructors. The block takes the names of its entries from the assignment, so
that no premise relates the name digests of the constructors to names.

The theorems here do not mention the contents of the history. They also hold
for a block that is already in it, or for a second row that asks for the same
block. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Core Core.Families Core.Admission
open Family (Empty.IsRoute)
open Family.DirectBatch (DirectBlock IsRoute rule_of_route)
open Family.Constructors (SlotAt)
open FamilySoundness.NestedPublicContextFold (foldFacts declFacts familyFacts blockFacts entryFacts)

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}
  {ids : Assignment} {ds : List Declaration} {Γ : Context} {n : Nat}

/-- The checks of the exported key beside `Layout`. -/
structure Checks (key : OracleCircuit) : Prop where
  empty : Family.Empty.Checks key
  direct : Family.DirectBatch.Checks key
  levels : Family.LevelExports.checkAll key = true

/-- A block of one of the direct rules, as the rows of the batch decode it. -/
inductive Decoded (b : Batch key params log) (ids : Assignment) where
  | empty (y : Batch.Package b) (own : Empty.IsRoute y.route)
  | direct {K : Family.Constructors.Key} {last first : F} (x : DirectBlock b ids K last first)

namespace Decoded

/-- The block without its names. -/
noncomputable def raw : Decoded b ids → Block
  | .empty y _ => b.emptyBlock ids (fun _ => .anonymous) y.frame
  | .direct x => x.block fun _ => .anonymous

/-- The block of the family rules, named by the assignment. -/
noncomputable def block (s : Decoded b ids) : Block := nameBlock ids.name s.raw

/-- The first rank of the block's span. -/
def first : Decoded b ids → F
  | .empty y _ => Family.Empty.firstRank y.frame
  | .direct (first := first) _ => first

/-- The rank at which the block is admitted. -/
def last : Decoded b ids → F
  | .empty y _ => Family.Empty.lastRank y.frame
  | .direct (last := last) _ => last

variable (s : Decoded b ids)

/-- Any names that agree with the assignment give the same block. -/
theorem block_of_label {name : Digest → ConLeche.Name} (y : Batch.Package b) (own : Empty.IsRoute y.route)
    (label : ∀ e ∈ (b.emptyBlock ids name y.frame).entries, ids.name e.constant.index = e.constant.name) :
    (Decoded.empty y own : Decoded b ids).block = b.emptyBlock ids name y.frame :=
  (show _ = nameBlock ids.name _ from rfl).trans (named_of_label label)

theorem direct_of_label {K : Family.Constructors.Key} {last first : F} (x : DirectBlock b ids K last first)
    {name : Digest → ConLeche.Name}
    (label : ∀ e ∈ (x.block name).entries, ids.name e.constant.index = e.constant.name) :
    (Decoded.direct x).block = x.block name := by
  refine Eq.trans ?_ (named_of_label label)
  simp only [block, raw, nameBlock, DirectBlock.block, Family.Constructors.block, List.map_cons, List.map_nil,
    nameMember, Family.Constructors.member, List.map_map]
  rfl

/-- The assignment names every entry. -/
theorem labels : ∀ e ∈ s.block.entries, ids.name e.constant.index = e.constant.name := label_named

theorem active (checks : Checks key) (y : Batch.Package b) (own : Empty.IsRoute y.route) :
    Judgment.Normal.Active params b.events Family.Empty.rule y.frame :=
  Family.Empty.active_of_row checks.empty.row b.evaluated.bounds y.member y.active own

section Facts
variable (layout : Layout key) (setup : Setup params log) (checks : Checks key)
include layout setup checks

omit setup in
/-- The span of the block is staged and its ranks have 28 bits. -/
theorem ranks : 0 < s.first.val ∧ s.first.val < s.last.val ∧ s.last.val < 2 ^ 28 := by
  cases s with
  | empty y own =>
    have ranks := Family.Empty.ranks_of_active checks.empty.spans b.evaluated
      (Judgment.Routing.of_batch b.evaluated layout.points.judgments layout.points.ranks) (active checks y own)
    exact ⟨ranks.positive, ranks.staged, ranks.bounded⟩
  | direct x => exact Spans.staged_bounds b.evaluated checks.empty.spans x.decoded.header.span

/-- **The roles.** Each entry of the block has a package address of its role. -/
theorem bound : Point.BoundFamily log (Judgment.references log ids.slot) s.block := by
  have staged : s.last ≠ 0 := by
    intro zero
    have := (s.ranks layout checks).2.1
    rw [zero] at this
    exact absurd this (Nat.not_lt_zero _)
  have raw : Point.BoundFamily log (Judgment.references log ids.slot) s.raw := by
    cases s with
    | empty y own =>
      obtain ⟨_, replay⟩ := setup.replay
      have active := active checks y own
      exact Family.Empty.bound_family b.evaluated active (Family.Empty.commitment_of_active replay
        setup.functional b.logged b.evaluated checks.empty.privacy active)
    | direct x =>
      have role {id kind nu ty hasValue role : F} {name : List F}
          (slot : SlotAt b.events id kind nu ty hasValue (Decoded.direct x).last name)
          (family : role ∈ ([0, 1, 2] : List F)) (kindAt : kind = 4 + role) :
          Point.PackageMember log (Judgment.references log ids.slot) ((b.localReader ids).slot id) 54 role := by
        obtain ⟨_, _, _, _, sent⟩ := slot
        exact role_of_slot layout setup ids sent family kindAt staged
      intro e mem
      change e ∈ (Family.Constructors.block ..).entries at mem
      rw [Family.Constructors.entries_eq] at mem
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | ⟨⟨c, j⟩, inside, rfl⟩ | rfl
      · exact role (role := 0) x.decoded.header.former (by decide) (by decide)
      · obtain ⟨y, listed, rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx inside)
        obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp listed
        exact role (role := 1) (x.decoded.whole.good i y found).slot (by decide) (by decide)
      · obtain ⟨_, slot, _⟩ := x.decoded.header.recursor
        exact role (role := 2) slot (by decide) (by decide)
  intro e mem
  rw [block, entries_named] at mem
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
  exact raw e inside

/-- The history that records the block, once it has been admitted. -/
theorem recorded (ok : Admitted ids log ds Γ) :
    Point.Recorded log (Judgment.references log ids.slot) ids.name (.family s.block :: ds) :=
  ok.family_recorded s.labels (s.bound layout setup checks)

/-- The entries of the block have distinct indices. -/
theorem indices (families : b.FamilyIds) : (s.block.entries.map (·.constant.index)).Nodup := by
  have raw : (s.raw.entries.map (·.constant.index)).Nodup := by
    cases s with
    | empty y own =>
      obtain ⟨_, replay⟩ := setup.replay
      have active := active checks y own
      have ne := Family.Empty.slots_ne (slot := ids.slot) (key := key) (params := params) b.evaluated active
        (Family.Empty.commitment_of_active replay setup.functional b.logged b.evaluated checks.empty.privacy active)
        setup.good ids.distinct
      simpa [raw, Batch.emptyBlock, Family.Empty.entries_eq, Family.Empty.member] using ne
    | direct x =>
      have nodup := (Family.Constructors.slots_nodup (checks.direct.setting layout setup b ids)
        checks.direct.constructors.names x.decoded.header x.decoded.whole).map
          (b.local_injective ids layout setup checks.direct.identities families)
      rw [raw, DirectBlock.block, Family.Constructors.entries_map (·.index)]
      simpa [Family.Constructors.slots, Family.Constructors.constant, Function.comp_def] using nodup
  rw [block, entries_named, List.map_map]
  exact raw

/-- The entries of the block have distinct names. -/
theorem names (families : b.FamilyIds) : (s.block.entries.map (·.constant.name)).Nodup := by
  rw [← List.map_congr_left s.labels]
  simpa [Function.comp_def] using (s.indices layout setup checks families).map ids.labels

/-- Every declared type of the block is closed. -/
theorem types : ∀ e ∈ s.block.entries, Closed e.universes e.constant.type := by
  have raw : ∀ e ∈ s.raw.entries, Closed e.universes e.constant.type := by
    cases s with
    | empty y own =>
      have active := active checks y own
      have store : Judgment.Application.Store key params b.w.publicValues _ b.w.traces b.events (b.localReader ids) :=
        ⟨b.evaluated, checks.empty.expressions, checks.empty.arrays,
          Arrays.agrees b.evaluated checks.empty.levels checks.empty.arrays (b.localReader ids)⟩
      exact Family.Empty.types_closed checks.empty.slots b.evaluated store active
        (Family.Empty.major_read (name := fun _ => .anonymous) b.evaluated store rfl checks.empty.levels
          checks.empty.levelParams active).2
    | direct x =>
      exact Family.Constructors.types_closed (checks.direct.setting layout setup b ids)
        checks.direct.constructors.slots x.decoded.header x.decoded.whole (x.kFlag == 1)
  rw [block, entries_named]
  intro e mem
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
  exact raw e inside

end Facts

/-- An entry of the raw block declares its slot in each history that contains
the named block. -/
theorem declares {id arity : Nat} {ty : VLean.Expr}
    (entry : ∃ e ∈ s.raw.entries, e.constant.index = id ∧ e.universes = arity ∧ e.constant.type = ty)
    (listed : Declaration.family s.block ∈ ds) : GroupedExport.Declared ds id arity ty := by
  obtain ⟨e, mem, index, count, type⟩ := entry
  refine .family _ (nameEntry ids.name e) listed ?_ index count type
  rw [block, entries_named]
  exact List.mem_map_of_mem mem

end Decoded

/-! ### The block of an export -/

/-- Every slot of a direct block has a record at the last rank. -/
theorem _root_.VLean.K.Family.DirectBatch.DirectBlock.slot_of_mem {K : Family.Constructors.Key}
    {last first id : F} (x : DirectBlock b ids K last first)
    (inside : id ∈ Family.Constructors.slots K x.items) :
    ∃ kind arity ty name, SlotAt b.events id kind arity ty 0 last name := by
  simp only [Family.Constructors.slots, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at inside
  rcases inside with rfl | ⟨y, mem, rfl⟩ | rfl
  · exact ⟨_, _, _, _, x.decoded.header.former⟩
  · obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨_, _, _, _, (x.decoded.whole.good j y found).slot⟩
  · obtain ⟨_, record, _⟩ := x.decoded.header.recursor
    exact ⟨_, _, _, _, record⟩

/-- What an export says about a block: the block is admitted no later than the
export is needed, and every history that contains it declares the export. -/
structure Serves (x : Batch.Package b) (s : Decoded b ids) : Prop where
  rank : ∀ {n}, x.Needed n → s.last.val ≤ n
  seen : ∀ {n ds}, x.Needed n → Declaration.family s.block ∈ ds → x.Seen ids ds

/-- A type published by one block belongs to one of its entries. -/
private theorem entry_of_fact {raw : Block} {id arity : Nat} {ty : VLean.Expr}
    (fact : FamilySoundness.NestedPublicSourceCertificate.Fact.type id arity ty 0 ∈ foldFacts [.family raw]) :
    ∃ e ∈ raw.entries, e.constant.index = id ∧ e.universes = arity ∧ e.constant.type = ty := by
  simp only [foldFacts, declFacts, familyFacts,
    blockFacts, List.append_nil, List.mem_append, List.mem_flatMap] at fact
  rcases fact with ⟨e, mem, own⟩ | ⟨m, _, own⟩
  · refine ⟨e, mem, ?_⟩
    simp only [entryFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with (((own | own) | own) | own) | own
    · simp_all
    · split at own <;> simp_all
    · simp [Option.bind_eq_some_iff] at own
    · simp [Option.bind_eq_some_iff] at own
    · split at own <;> simp_all
  · simp at own

/-- A local source is needed at the rank in the slot record. -/
private theorem rank_of_record (layout : Layout key) (checks : Checks key) {x : Batch.Package b}
    {s : Decoded b ids} {kind arity ty v hasValue ax : F} {tail : List F}
    (record : ((7, x.id :: kind :: arity :: ty :: v :: hasValue :: ax :: s.last :: tail), (1 : F)) ∈ b.events)
    (need : x.Needed n) : s.last.val ≤ n := by
  cases need with
  | source shape _ =>
    have read := x.read
    rw [shape] at read
    have same := Slot.PointNames.slot_agrees b.evaluated record read
    simp only [List.cons.injEq] at same
    exact le_of_eq (congrArg Fin.val same.2.2.2.2.2.2.1)
  | exported => exact le_of_lt (s.ranks layout checks).2.2

/-- **The decoded block of an export of AIR 213 or 214.** -/
theorem block_of_package (layout : Layout key) (setup : Setup params log) (checks : Checks key)
    (families : b.FamilyIds) (ids : Assignment) (x : Batch.Package b)
    (air : x.route.air = 213 ∨ x.route.air = 214) : ∃ s : Decoded b ids, Serves x s := by
  by_cases own : Empty.IsRoute x.route
  · refine ⟨.empty x own, ?_, ?_⟩
    · intro n need
      have slots := Family.Empty.slots_of_active (Decoded.active checks x own)
      rcases Family.Empty.listed_iff.mp ⟨x.active.listed, own⟩ with eq | eq
      · refine rank_of_record layout checks (kind := cell x.frame.cur 9) (arity := cell x.frame.cur 10)
          (ty := cell x.frame.cur 11) (v := cell x.frame.cur 12) (hasValue := cell x.frame.cur 13)
          (ax := cell x.frame.cur 14) (tail := L.cols x.frame.cur 16 16) ?_ need
        have sent := slots.former
        change ((7, cell x.frame.cur x.route.occurrence :: _), (1 : F)) ∈ _
        rw [eq]
        change _ ∈ _ at sent
        rw [Decoded.last, ← slots.formerRank]
        exact sent
      · refine rank_of_record layout checks (kind := cell x.frame.cur 36) (arity := cell x.frame.cur 37)
          (ty := cell x.frame.cur 38) (v := cell x.frame.cur 39) (hasValue := cell x.frame.cur 40)
          (ax := cell x.frame.cur 41) (tail := L.cols x.frame.cur 43 16) ?_ need
        have sent := slots.recursor
        change ((7, cell x.frame.cur x.route.occurrence :: _), (1 : F)) ∈ _
        rw [eq]
        rw [Decoded.last, ← slots.recursorRank]
        exact sent
    · intro n ds _ listed
      refine (Decoded.empty x own).declares ?_ listed
      have seen := b.empty_declared (ids := ids) (ds := []) (name := fun _ => .anonymous) checks.empty x.member
        x.active own x.read
      cases seen with
      | family y e mem inside index count type =>
        cases List.mem_singleton.mp mem
        exact ⟨e, inside, index, count, type⟩
      | nested _ _ mem | auxiliary _ _ mem => cases List.mem_singleton.mp mem
      | published fact => exact entry_of_fact fact
  · have package : x.route.air = 214 ∨ x.route.air = 213 ∧ x.route.gateCol ≠ 0 := by
      rcases air with air | air
      · exact .inr ⟨air, fun gate => own ⟨air, gate⟩⟩
      · exact .inl air
    obtain ⟨t, own⟩ := rule_of_route x.active.listed package
    have live := Family.DirectBatch.active_of_row checks.direct b x.member x.active own
    obtain ⟨y⟩ := Family.DirectBatch.block_of_active layout setup checks.direct ids live
    have inside := Family.DirectBatch.exported_slot layout setup checks.direct families x.active.listed own live y rfl
    refine ⟨.direct y, ?_, ?_⟩
    · intro n need
      obtain ⟨_, _, _, _, _, _, _, _, record⟩ := y.slot_of_mem inside
      exact rank_of_record layout checks (s := .direct y) record need
    · intro n ds need listed
      have use : Family.DirectBatch.Used b x.route x.air x.frame x.out := by
        cases need with
        | source _ source => exact .inl ⟨_, source⟩
        | exported provider => exact .inr ⟨_, _, _, provider⟩
      have entry := y.entry_of_slot (nameOf := fun _ => .anonymous) inside x.read
      have seen := (Decoded.direct y).declares entry listed
      change GroupedExport.Declared ds (ids.slot (Address.read b.w.traces _)) _ _ at seen
      rwa [Family.DirectBatch.exported_address layout setup x.member x.active own use] at seen

end VLean.K.History.Direct
