import Proof.K.History.Installation
import Proof.K.History.Stage.SealTypes.Rows

/-! The provisional types of an ordinary staged block, in the two stages after
its types are formed.

Up to `ready` a request inside the span of the seal can only read a type
former of the block. Between `ready` and the last rank it can also read a
constructor or a recursor. A slot whose last rank is before the last rank of
the seal is already in the history. Any other slot that is available before the
last rank of the seal has an AdmissionSpan that meets the span of the seal, so
it has the rank of the seal and is a slot of the decoded block. -/

set_option autoImplicit false
namespace VLean.K.History

open Swirl J0 Expressions Core.Admission Core.Families
open Judgment.Application (Store)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ Δ : Context} {n j : Nat} {r : Frame} {es : List Family.Seal.Entry}

theorem Batch.PackageChecks.sealTypes (checks : Batch.PackageChecks key)
    (slots : Stage.SealTypes.checkInventory key = true) : Stage.SealTypes.Checks key := by
  exact ⟨slots, checks.staged.assembly.seal_, checks.parents.rows, checks.admissions⟩

namespace Stage.SealTypes

/-- A record of kind 4 at a slot of the block describes one of its types. -/
theorem former_of_slot {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {d : Decoders} (store : Store key params pvs heights traces events d)
    (levels : d.readLevels = Arrays.readLevels traces)
    (sealed : Family.Seal.Block key params pvs d traces events r es) (labels : Nat → ConLeche.Name)
    {id arity ty value hasValue ax last : F} {tail : List F} (inside : id ∈ Family.Location.slots es)
    (read : ((7, id :: 4 :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events) :
    ∃ x ∈ (Family.Decoded.block d traces labels r es).formers, x.constant.index = d.slot id ∧
      x.universes = arity.val ∧ x.constant.type = readExpr d traces ty := by
  have agree {start : Nat} {f : Frame} (sent : ((7, L.cols f.cur start 24), (1 : F)) ∈ events)
      (same : cell f.cur start = id) :
      4 = cell f.cur (start + 1) ∧ arity = cell f.cur (start + 2) ∧ ty = cell f.cur (start + 3) := by
    subst same
    have fields := Nested.Publication.record_agree store.batch (by decide) read sent
    have field (n : Nat) := congrArg (fun l : List F => l[n]?) fields
    exact ⟨Option.some.inj (field 0), Option.some.inj (field 1), Option.some.inj (field 2)⟩
  simp only [Family.Location.slots, List.mem_append, List.mem_map, List.mem_flatMap] at inside
  rcases inside with (⟨e, mem, same⟩ | ⟨e, mem, x, inside, same⟩) | ⟨e, mem, same⟩
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_, rfl, rfl⟩ := agree ((sealed.rows.entry at_).1.active.record (bus := 7) (start := 29)
      (width := 24) (by decide)) same
    subst same
    exact ⟨⟨(Family.Decoded.member d traces labels e).former, .former i, _⟩,
      List.mem_map.mpr ⟨(Family.Decoded.member d traces labels e, i),
        List.mem_zipIdx_iff_getElem?.mpr (Family.Decoded.member_at at_), rfl⟩, rfl,
      (Family.Location.former_universes store levels sealed labels at_).1, rfl⟩
  · obtain ⟨_, at'⟩ := List.mem_iff_getElem?.mp inside
    have kind := (agree (((sealed.rows.constructors e mem).row at').1.active.record (bus := 7)
      (start := 166) (width := 24) (by decide)) same).1
    exact absurd (kind.trans (sealed.owned e mem x inside).facts.kind) (by decide)
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    have kind := (agree ((sealed.rows.entry at_).1.active.record (bus := 7) (start := 233)
      (width := 24) (by decide)) same).1
    exact absurd (kind.trans (sealed.placed e mem).facts.recursor) (by decide)

end Stage.SealTypes

namespace Batch
open Stage.SealTypes

variable (b : Batch key params log) (ids)

/-- The unit request `[1, block, first, last]` for the span of the seal. -/
theorem seal_span
    (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r) :
    ((59, [1, cell r.cur 19, cell r.cur 26, cell r.cur 90]), (1 : F)) ∈ b.events :=
  span_of_seal row

/-- A slot with an earlier last rank has its type in the history, at any rank
at which it is available. -/
private theorem settled {route : ExportCore.Route} {a : Air} {f : Frame} {out : List Event}
    {id kind arity ty value hasValue ax last : F} {tail : List F}
    (ok : Admitted ids log ds Γ) (past : b.Covered ids ds n) (lt : last.val < n)
    (selected : route.air ∈ [211, 212, 213, 214, 242])
    (read : ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ b.events)
    (source : Slot.SourceRow key params b.events 26 id [last] route a f out)
    (address : Address.read b.w.traces id = (route.entry params f).address) (q : Nat) :
    Γ.1.constType ((b.localReader ids).slot id) arity.val (readExpr (b.localReader ids) b.w.traces ty) q := by
  obtain rfl := source.slot
  let x : Package b := ⟨route, a, f, out, kind, arity, ty, _, source.member, source.active, selected, read⟩
  have known := past x lt (.source (v := value) (hasValue := hasValue) (ax := ax) (tail := tail) rfl source)
  have old := (FamilySoundness.NestedPublicContextFold.admits_inv ok.reaches).1 _
    (GroupedExport.Declared.fact known)
  change Γ.1.constType (ids.slot (Address.read b.w.traces _)) _ _ _
  rw [address]
  exact type_at_rank ok.reaches old _

section
variable (layout : Layout key) (setup : Setup params log) (checks : PackageChecks key)
  (slots : Stage.SealTypes.checkInventory key = true)
  (row : Family.Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
  (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
include layout checks slots row sealed

/-- A slot that is available before the last rank of the seal, and that is not
complete before this rank, is a slot of the block. Up to `ready` it is one of
the types. -/
theorem seal_slot {id kind arity ty value hasValue ax last rank : F} {tail : List F}
    (read : ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ b.events)
    (positive : rank ≠ 0) (before : rank.val ≤ last.val)
    (available : Slot.Available b.events id kind ty last rank)
    (below : rank.val < (cell r.cur 90).val) (late : (cell r.cur 90).val ≤ last.val) :
    id ∈ Family.Location.slots es ∧ (rank.val ≤ (cell r.cur 74).val → kind = 4) := by
  have own := checks.sealTypes slots
  have spans := checks.nested.members.spans
  have span := b.seal_span row
  have bounds := Spans.staged_bounds b.evaluated spans span
  have nonzero : last ≠ 0 := by
    rintro rfl
    exact positive (Fin.ext (Nat.le_zero.mp before))
  have sent := ((Slot.owner_of_request b.evaluated layout.judgments.declarations.owner read).origin.resolve_left
    fun zero => nonzero zero.1).2
  have inside (same : last = cell r.cur 90) : id ∈ Family.Location.slots es :=
    slot_of_declared own b.evaluated row sealed (same ▸ sent)
  cases available with
  | atSlot same => exact absurd below (Nat.not_lt.mpr (same ▸ late))
  | family _ kind staged _ _ =>
    have same := (Spans.intersecting_agree b.evaluated spans staged span
      ⟨below.le, bounds.2.1.le.trans late⟩).2.2.2
    exact ⟨inside same, fun _ => kind⟩
  | nested _ first request lower _ =>
    obtain ⟨_, staged, starts⟩ := Completed.span_of_stage_request b.evaluated checks.nested.members.stages request
    have same := (Spans.intersecting_agree b.evaluated spans staged span
      ⟨(starts.trans lower.le).trans below.le, bounds.2.1.le.trans late⟩).2.2.2
    subst same
    have ready := ready_of_provisional own b.evaluated row sealed request
    exact ⟨inside rfl, fun early => absurd lower (Nat.not_lt.mpr (ready ▸ early))⟩

include setup

/-- **Types up to `ready`.** Besides the history, a request reads only the
types of the block. -/
theorem formers_available (ok : Admitted ids log ds Γ) (past : b.Covered ids ds n)
    (le : (cell r.cur 90).val ≤ n)
    (prior : ∀ {i u t q}, Γ.1.constType i u t q → Δ.1.constType i u t q)
    (types : ∀ e ∈ (b.familyBlock ids r es).formers, ∀ q,
      Δ.1.constType e.constant.index e.universes e.constant.type q) :
    Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events (b.localReader ids) Δ log
      ((cell r.cur 74).val + 1) (fun i => i ∈ [211, 212, 213, 214, 242]) := by
  have facts := b.store ids layout setup
  have store : Store key params b.w.publicValues _ b.w.traces b.events (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, facts.agrees⟩
  intro id arity ty rank kind value hasValue ax last tail route a f out selected _ read positive early
    before _ available source address _
  rcases Nat.lt_or_ge last.val (cell r.cur 90).val with done | late
  · exact prior (b.settled ids ok past (done.trans_le le) selected read source address _)
  have ready := Nat.le_of_lt_succ early
  obtain ⟨inside, former⟩ := b.seal_slot ids layout checks slots row sealed read positive before available
    (ready.trans_lt sealed.seal_.ready_lt) late
  obtain rfl := former ready
  obtain ⟨x, mem, index, count, type⟩ := former_of_slot store facts.levels sealed ids.name inside read
  exact index ▸ count ▸ type ▸ types x mem _

/-- **Types before the last rank.** Besides the history, a request reads only
entries of the block. -/
theorem entries_available (ok : Admitted ids log ds Γ) (past : b.Covered ids ds n)
    (le : (cell r.cur 90).val ≤ n)
    (prior : ∀ {i u t q}, Γ.1.constType i u t q → Δ.1.constType i u t q)
    (types : ∀ e ∈ (b.familyBlock ids r es).entries, ∀ q,
      Δ.1.constType e.constant.index e.universes e.constant.type q) :
    Judgment.LocalTypes key params b.w.publicValues b.w.traces b.events (b.localReader ids) Δ log
      (cell r.cur 90).val (fun i => i ∈ [211, 212, 213, 214, 242]) := by
  have facts := b.store ids layout setup
  have store : Store key params b.w.publicValues _ b.w.traces b.events (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, facts.agrees⟩
  intro id arity ty rank kind value hasValue ax last tail route a f out selected _ read positive below
    before _ available source address _
  rcases Nat.lt_or_ge last.val (cell r.cur 90).val with done | late
  · exact prior (b.settled ids ok past (done.trans_le le) selected read source address _)
  have inside := (b.seal_slot ids layout checks slots row sealed read positive before available below late).1
  obtain ⟨_, x, mem, index, count, type⟩ :=
    Family.Location.entry_of_slot store facts.levels sealed ids.name inside read
  exact index ▸ count ▸ type ▸ types x mem _

end
end Batch
end VLean.K.History
