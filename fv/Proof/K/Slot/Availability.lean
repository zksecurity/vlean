import Proof.K.Slot.Type
import Proof.K.Spans

/-! A zero type rank must come from an imported slot. A local type may
be available earlier than its declaration, but an intermediate stage
cannot turn it into an import. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {id kind arity ty rank finalRank : F} {valid : Entry → Prop}
  {arena : Nat → Vector F 8} {log : J0.Log}

theorem Available.bounds (position : Available events id kind ty finalRank rank)
    (batch : Batch key params pvs heights traces events) (spans : Spans.checkInventory key = true) :
    finalRank = rank ∨ (0 < rank.val ∧ rank.val < finalRank.val) := by
  cases position with
  | atSlot eq => exact .inl eq
  | family _ _ span _ _ =>
    obtain ⟨positive, early, _⟩ := Spans.staged_bounds batch spans span
    exact .inr ⟨positive, early⟩
  | nested _ _ _ lower upper => exact .inr ⟨Nat.zero_lt_of_lt lower, upper⟩

theorem Available.zero_iff (position : Available events id kind ty finalRank rank)
    (batch : Batch key params pvs heights traces events) (spans : Spans.checkInventory key = true) :
    rank = 0 ↔ finalRank = 0 := by
  rcases position.bounds batch spans with rfl | ⟨pos, lt⟩
  · rfl
  · constructor
    · intro h
      rw [h] at pos
      exact False.elim (Nat.lt_irrefl 0 pos)
    · intro h
      rw [h] at lt
      exact False.elim (Nat.not_lt_zero _ lt)

/-- At rank zero the actual slot source issues an ImportCore request.
The batch log opens its entry, and the previous batch supplies its meaning. -/
theorem TypeRecord.imported
    (record : TypeRecord events id arity ty 0)
    (batch : Batch key params pvs heights traces events) (owner : checkOwner key = true)
    (sourcesOk : checkSources key = true) (spans : Spans.checkInventory key = true)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (prior : ImportsBacked log valid events) :
    ∃ (kind value hasValue ax : F) (tail : List F) (route : ExportCore.Route)
        (a : Air) (r : Frame) (out : List Event),
      ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: 0 :: tail), (1 : F)) ∈ events ∧
      SourceRow key params events 27 id [] route a r out ∧
      ((41, id :: route.output.read params r), (1 : F)) ∈ events ∧
      Address.read traces id = (route.entry params r).address ∧
      Entry.Opens log (route.output.read params r) (route.entry params r) ∧
      valid (route.entry params r) := by
  obtain ⟨_, _, _, _, last, _, _, _, _, _, sent, position, address, opens, cases⟩ :=
    record.source batch owner sourcesOk replay compress good prior
  have zero := (position.zero_iff batch spans).mp rfl
  subst last
  rcases cases with ⟨_, source, prior⟩ | ⟨nonzero, _⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, sent, source, source.request, address, opens, prior⟩
  · exact (nonzero rfl).elim

/-- Only the type's own rank is below the rank of the rule using it.
The final admission of the enclosing declaration may come later. -/
theorem TypeRecord.local_source
    (record : TypeRecord events id arity ty rank) (nonzero : rank ≠ 0)
    (batch : Batch key params pvs heights traces events) (owner : checkOwner key = true)
    (sourcesOk : checkSources key = true) (spans : Spans.checkInventory key = true)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events) :
    ∃ (kind value hasValue ax last : F) (tail : List F) (route : ExportCore.Route)
        (a : Air) (r : Frame) (out : List Event),
      ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ events ∧
      Available events id kind ty last rank ∧
      rank.val ≤ last.val ∧ last.val < 2 ^ 28 ∧
      SourceRow key params events 26 id [last] route a r out ∧
      Address.read traces id = (route.entry params r).address ∧
      Entry.Opens log (route.output.read params r) (route.entry params r) := by
  obtain ⟨_, _, _, _, last, _, sent, position⟩ := record
  have slot := owner_of_request batch owner sent
  have le : rank.val ≤ last.val := by
    rcases position.bounds batch spans with rfl | early
    · exact le_rfl
    · exact early.2.le
  rcases slot.origin with ⟨zero, _⟩ | ⟨_, req⟩
  · exact (nonzero ((position.zero_iff batch spans).mpr zero)).elim
  obtain ⟨route, a, r, out, source⟩ := source_of_request batch sourcesOk (.inl rfl) req
  exact ⟨_, _, _, _, _, _, route, a, r, out, sent, position, le, slot.rankBound,
    source, source.address batch replay, source.opens replay compress⟩

end VLean.K.Slot
