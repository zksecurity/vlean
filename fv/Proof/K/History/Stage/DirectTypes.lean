import Proof.K.History.Stage.DirectTypes.Root
import Proof.K.History.Stage.DirectTypes.Rank
import Proof.K.History.Stage.DirectTypes.Package
import Proof.K.Judgment.DeclarationTypes

/-! The types that a direct or an empty block can read before its last rank.

A type request below the last rank of the block has one of two sources. If the
record of the slot ends before the block, then the history declares its type.
Otherwise the slot is a stage of a span that meets the span of the block, so it
ends at the same rank. All members of one rank have one bound root, and blocks
under one bound root have the same slots. So the slot belongs to this block,
and the record of an entry at this slot has the same type. No hypothesis says
that the slot is one of the block. -/
set_option autoImplicit false
namespace VLean.K.History.Stage
open Swirl J0 Expressions Core.Admission Core.Families
open FamilySoundness.NestedPublicContextFold (admits_inv)
open Slot.FamilyIds (grouped_of_code)
open Reuse (Stored UnderRoot)
open private not_fact from Proof.K.Slot.Kind.Point

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  {ids : Assignment} {ds : List Declaration} {Γ Δ : Context} {n : Nat}

section Block
variable (checks : Batch.PackageChecks key) (s : Direct.Decoded b ids)
include checks

/-- The block requests its span. The empty rule has owner zero, a direct rule
has the array of its constructors as the owner. -/
theorem direct_span : ∃ owner : F, ((59, [1, owner, s.first, s.last]), (1 : F)) ∈ b.events := by
  cases s with
  | empty y own =>
    exact ⟨0, (Direct.Decoded.active checks.direct y own).request (bus := 59)
      (message := [.lit 1, .lit 0, .cur 32, .cur 68]) (by decide)⟩
  | direct x => exact ⟨_, x.decoded.header.span⟩

/-- The first entry of the block is a former whose record ends at the last rank. -/
theorem direct_former : ∃ (id u ty v hasValue ax : F) (tail : List F),
    ((7, id :: 4 :: u :: ty :: v :: hasValue :: ax :: s.last :: tail), (1 : F)) ∈ b.events ∧
      ∃ m ∈ s.block.members, m.former.index = (b.localReader ids).slot id := by
  cases s with
  | empty y own =>
    have slots := Family.Empty.slots_of_active (Direct.Decoded.active checks.direct y own)
    have sent := slots.former
    simp only [L.cols, List.range', List.map_cons, slots.formerKind, slots.formerRank] at sent
    exact ⟨_, _, _, _, _, _, _, sent, _, List.mem_singleton_self _, rfl⟩
  | direct x =>
    obtain ⟨_, _, _, _, sent⟩ := x.decoded.header.former
    exact ⟨_, _, _, _, _, _, _, sent, _, List.mem_singleton_self _, rfl⟩

end Block

/-- A slot that is available inside a span, but whose record does not end
before the span, is a stage of a member that ends with the span. -/
theorem last_of_available (layout : Layout key) (checks : MemberChecks key)
    {tag owner first finish : F} (current : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events)
    (ordered : first.val ≤ finish.val) {id kind ty last rank : F} {rest : List F}
    (sent : ((7, id :: kind :: rest), (1 : F)) ∈ b.events)
    (available : Slot.Available b.events id kind ty last rank)
    (below : rank.val < finish.val) (late : finish.val ≤ last.val) :
    last = finish ∧ kind ∈ ([4, 5, 6] : List F) := by
  cases available with
  | atSlot same => exact absurd (same ▸ late) (Nat.not_le_of_lt below)
  | family _ inductiveKind span _ _ =>
    exact ⟨(Spans.intersecting_agree b.evaluated checks.spans span current
      ⟨below.le, ordered.trans late⟩).2.2.2, inductiveKind ▸ List.mem_cons_self⟩
  | nested _ _ request lower _ =>
    obtain ⟨_, span, starts⟩ := Completed.span_of_stage_request b.evaluated checks.stages request
    refine ⟨(Spans.intersecting_agree b.evaluated checks.spans span current
      ⟨((starts.trans_lt lower).trans below).le, ordered.trans late⟩).2.2.2, ?_⟩
    obtain ⟨_, _, member, read⟩ := Slot.Staged.slot_of_request b.evaluated layout.stages request
    have same := Slot.PointNames.slot_agrees b.evaluated sent read
    simp only [List.cons.injEq] at same
    exact same.1 ▸ member

section Main
variable (layout : Layout key) (setup : Setup params log) (checks : Batch.PackageChecks key)
  (s : Direct.Decoded b ids)
include layout setup checks

/-- **Membership.** A package whose record ends at the last rank of the block
is an entry of the block, with its universe count and its type. -/
theorem entry_of_rank (x : Batch.Package b) {v hasValue ax : F} {tail : List F}
    (record : x.rest = v :: hasValue :: ax :: s.last :: tail)
    (source : Slot.SourceRow key params b.events 26 x.id [s.last] x.route x.air x.frame x.out)
    (member : x.kind ∈ ([4, 5, 6] : List F))
    (address : Address.read b.w.traces x.id = x.address) :
    ∃ e ∈ s.block.entries, e.constant.index = ids.slot x.address ∧
      e.universes = x.arity.val ∧
      e.constant.type = readExpr (b.localReader ids) b.w.traces x.ty := by
  obtain ⟨_, replay⟩ := setup.replay
  have own : s.last ≠ 0 := Reuse.direct_rank layout checks.directEvidence s
  have sent := x.read
  rw [record] at sent
  have code := b.code_of_slot layout setup sent
  rw [address] at code
  have grouped := grouped_of_code layout replay setup.good source.active source.member b.logged
    (not_fact source.listed) (code ▸ member)
  obtain ⟨p, d, shown, placed, seen⟩ :=
    package_placed b layout setup checks ids x grouped (.source record source)
  obtain ⟨c, inside, index, stored⟩ := placed.slots.from_declaration shown seen
  obtain ⟨id, _, _, _, _, _, _, former, m, among, slot⟩ := direct_former b checks s
  obtain ⟨at_, bound, here⟩ := bound_of_slot b layout setup checks ids sent member own
  obtain ⟨at', bound', there⟩ :=
    bound_of_slot b layout setup checks ids former List.mem_cons_self own
  obtain rfl := Family.Common.common_self b layout setup checks.common s.last
    ⟨_, _, here⟩ ⟨_, _, there⟩
  have block := direct_placed b layout setup checks ids s
  obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp among
  have under : UnderRoot log bound (ids.address c.index) := by
    rw [index, ids.address_slot, ← address]
    exact ⟨_, _, _, here.address⟩
  have under' : UnderRoot log bound (ids.address m.former.index) := by
    rw [slot]
    change UnderRoot log bound (ids.address (ids.slot (Address.read b.w.traces id)))
    rw [ids.address_slot]
    exact ⟨_, _, _, there.address⟩
  have shared := placed.shape.shared_of_under setup.good setup.functional block.shape inside
    (Reuse.mem_constants.mpr (.former found)) under under'
  obtain ⟨y, hit, same⟩ := placed.shape.overlap_of_addressed block.shape setup.good setup.functional
    placed.slots.addressed block.slots.addressed shared c inside
  obtain ⟨e, listed, rfl⟩ := List.mem_map.mp ((List.mem_append.mp hit).resolve_right (by simp))
  have stored' := block.slots.entries e listed
  rw [← same, index] at stored'
  obtain ⟨count, type⟩ := Reuse.Stored.unique layout setup checks.reuse stored' stored
  exact ⟨e, listed, same.symm.trans index, count, type⟩

/-- **Local types of a direct or an empty block.** Let `Δ` have the types of the
history and those of the entries. Then each type request below the last rank of
the block, for a slot of a package, holds in `Δ`. -/
theorem direct_local_types (ok : Admitted ids log ds Γ) (past : b.Covered ids ds n)
    (le : s.last.val ≤ n)
    (old : ∀ {i u : Nat} {t : VLean.Expr} {q : Nat}, Γ.1.constType i u t q → Δ.1.constType i u t q)
    (new : ∀ e ∈ s.block.entries, ∀ q : Nat,
      Δ.1.constType e.constant.index e.universes e.constant.type q) :
    Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events (b.localReader ids) Δ log
      s.last.val (fun i => i ∈ [211, 212, 213, 214, 242]) := by
  intro id arity ty rank kind value hasValue ax last tail route a r out
    selected _ read _ below _ _ available source address _
  have sent : ((7, cell r.cur route.occurrence :: kind :: arity :: ty :: value :: hasValue ::
      ax :: last :: tail), (1 : F)) ∈ b.events := by rw [source.slot]; exact read
  let x : Batch.Package b := ⟨route, a, r, out, kind, arity, ty, _, source.member, source.active,
    selected, sent⟩
  have origin : Slot.SourceRow key params b.events 26 x.id [last] route a r out := by
    change Slot.SourceRow _ _ _ _ (cell r.cur route.occurrence) _ _ _ _ _
    rw [source.slot]
    exact source
  change Δ.1.constType (ids.slot (Address.read b.w.traces id)) _ _ _
  rw [address]
  by_cases early : last.val < s.last.val
  · have known := past x (early.trans_le le) (.source (v := value) (hasValue := hasValue)
      (ax := ax) (tail := tail) rfl origin)
    exact old (type_at_rank ok.reaches
      ((admits_inv ok.reaches).1 _ (GroupedExport.Declared.fact known)) _)
  obtain ⟨_, span⟩ := direct_span b checks s
  obtain ⟨rfl, member⟩ := last_of_available b layout checks.nested.members span
    (s.ranks layout checks.direct).2.1.le read available below (Nat.le_of_not_gt early)
  obtain ⟨e, listed, index, count, type⟩ := entry_of_rank b layout setup checks s x rfl origin member
    (by
      change Address.read b.w.traces (cell r.cur route.occurrence) = _
      rw [source.slot]
      exact address)
  have known := new e listed rank.val
  rwa [index, count, type] at known

end Main
end VLean.K.History.Stage

#print axioms VLean.K.History.Stage.direct_span
#print axioms VLean.K.History.Stage.last_of_available
#print axioms VLean.K.History.Stage.bound_of_slot
#print axioms VLean.K.History.Stage.package_placed
#print axioms VLean.K.History.Stage.entry_of_rank
#print axioms VLean.K.History.Stage.direct_local_types
