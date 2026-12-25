import Proof.K.AxiomSets.Prior
import Proof.K.History.Stage.DirectTypes

/-! The types of a direct or an empty block. A type read below the last rank
of the block belongs to a slot that is complete before this rank, or to an
entry of the block. The block need not be in a history. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.FamilyPins
open Swirl K K.AxiomSets
open K.History (Layout Assignment Batch)
open private not_fact from Proof.K.Slot.Kind.Point

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : Batch key params log}
  {ids : Assignment}

/-- The counterpart of `K.AxiomSets.Prior.Staged.known_of_type`. -/
theorem direct_known_of_type (layout : Layout key) (setup : K.History.Setup params log)
    (checks : Batch.PackageChecks key) (s : K.History.Direct.Decoded b ids) {id arity ty q : F}
    (sent : ((24, [id, arity, ty, q]), (1 : F)) ∈ b.events) (lt : q.val < s.last.val) :
    Prior b ids s.last.val ((b.localReader ids).slot id) ∨
      ∃ e ∈ s.block.entries, e.constant.index = (b.localReader ids).slot id := by
  have inv := layout.judgments
  have ranks := (Bool.and_eq_true_iff.mp inv.constants).2
  obtain ⟨_, provider⟩ := Judgment.Constants.declaration_rank b.evaluated ranks sent
  obtain ⟨kind, value, hasValue, ax, last, tail, record, available⟩ :=
    Slot.type_of_provider b.evaluated inv.declarations.types provider
  rcases Nat.lt_or_ge last.val s.last.val with done | late
  · exact .inl ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, rfl, record, done⟩
  obtain ⟨_, span⟩ := K.History.Stage.direct_span b checks s
  obtain ⟨rfl, member⟩ := K.History.Stage.last_of_available b layout checks.nested.members span
    (s.ranks layout checks.direct).2.1.le record available lt late
  have own : s.last ≠ 0 := K.History.Reuse.direct_rank layout checks.directEvidence s
  obtain ⟨_, request⟩ :=
    (Slot.owner_of_request b.evaluated inv.declarations.owner record).origin.resolve_left (own ·.1)
  obtain ⟨route, a, r, out, source⟩ :=
    Slot.source_of_request b.evaluated inv.declarations.sources (.inl rfl) request
  obtain ⟨_, replay⟩ := setup.replay
  have address := source.address b.evaluated replay
  have code := b.code_of_slot layout setup record
  rw [address] at code
  have grouped := Slot.FamilyIds.grouped_of_code layout replay setup.good source.active source.member
    b.logged (not_fact source.listed) (code ▸ member)
  have here : ((7, cell r.cur route.occurrence :: kind :: arity :: ty ::
      (value :: hasValue :: ax :: s.last :: tail)), (1 : F)) ∈ b.events := by
    rw [source.slot]; exact record
  let x : Batch.Package b := ⟨route, a, r, out, kind, arity, ty, _, source.member, source.active,
    List.mem_cons_of_mem _ grouped, here⟩
  have origin : Slot.SourceRow key params b.events 26 x.id [s.last] x.route x.air x.frame x.out := by
    change Slot.SourceRow _ _ _ _ (cell r.cur route.occurrence) _ _ _ _ _
    rw [source.slot]
    exact source
  have named : Address.read b.w.traces x.id = x.address := by
    change Address.read b.w.traces (cell r.cur route.occurrence) = _
    rw [source.slot]
    exact address
  obtain ⟨e, listed, index, _⟩ :=
    K.History.Stage.entry_of_rank b layout setup checks s x rfl origin member named
  exact .inr ⟨e, listed, index.trans (congrArg ids.slot address).symm⟩

end VLean.EndToEnd.Selection.FamilyPins

#print axioms VLean.EndToEnd.Selection.FamilyPins.direct_known_of_type
