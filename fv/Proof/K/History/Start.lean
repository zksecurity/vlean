import Proof.K.History.Ordered

/-! No partially published family crosses the start of a different
admission span. At a package's first rank, its predecessors therefore
supply all earlier type requests. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core.Admission Core.Families FamilySoundness.NestedPublicContextFold

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : Batch key params log}
  {tag owner first finish : F} {ids : Assignment} {ds : List Declaration} {Γ : Context}
  {limit n : Nat}

/-- A span which starts strictly before this one also ends strictly
before it. Duplicate interval reads are harmless. -/
theorem ends_before (b : Batch key params log) (spans : Spans.checkInventory key = true)
    (current : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events)
    {block start last : F} (past : ((59, [1, block, start, last]), (1 : F)) ∈ b.events)
    (lt : start.val < first.val) : last.val < first.val := by
  obtain ⟨_, _, cases⟩ := Spans.unit_semantics b.evaluated spans current
  have le : first.val ≤ finish.val := by
    rcases cases with ⟨_, _, rfl⟩ | ⟨_, h⟩
    · exact le_rfl
    · exact h.le
  by_contra later
  have same := Spans.intersecting_agree b.evaluated spans past current
    ⟨lt.le.trans le, Nat.le_of_not_gt later⟩
  exact lt.ne (congrArg Fin.val same.2.2.1)

theorem available_before (b : Batch key params log) (checks : MemberChecks key)
    (current : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events)
    {id kind ty last rank : F} (available : Slot.Available b.events id kind ty last rank)
    (before : rank.val < first.val) : last.val < first.val := by
  cases available with
  | atSlot same => simpa only [same] using before
  | family _ _ span _ _ => exact b.ends_before checks.spans current span before
  | nested _ _ request lower _ =>
    obtain ⟨_, span, starts⟩ := Completed.span_of_stage_request b.evaluated checks.stages request
    exact b.ends_before checks.spans current span (starts.trans_lt (lower.trans before))

theorem Covered.blocks (covered : b.Covered ids ds n) (checks : MemberChecks key)
    (ok : Admitted ids log ds Γ)
    (current : ((59, [tag, owner, first, finish]), (1 : F)) ∈ b.events)
    (le : first.val ≤ n) : b.Blocks ids Γ first.val := by
  intro Δ eq id arity ty rank kind value hasValue ax last tail route a r out
    selected _ read _ below _ _ available source address _ _
  have lt := b.available_before checks current available below
  have sent : ((7, cell r.cur route.occurrence :: kind :: arity :: ty :: value :: hasValue ::
      ax :: last :: tail), (1 : F)) ∈ b.events := by rw [source.slot]; exact read
  let x : Package b := ⟨route, a, r, out, kind, arity, ty, _, source.member, source.active,
    selected, sent⟩
  have origin : Slot.SourceRow key params b.events 26 x.id [last] route a r out := by
    change Slot.SourceRow _ _ _ _ (cell r.cur route.occurrence) _ _ _ _ _
    rw [source.slot]
    exact source
  have known := covered x (lt.trans_le le) (.source (v := value) (hasValue := hasValue)
    (ax := ax) (tail := tail) rfl origin)
  have old := (admits_inv ok.reaches).1 _ (GroupedExport.Declared.fact known)
  rw [eq]
  change Γ.1.constType (ids.slot (Address.read b.w.traces id)) _ _ _
  rw [address]
  exact type_at_rank ok.reaches old _

theorem earlier_at_start (before : b.Earlier ids ds limit) (le : first.val ≤ limit) :
    b.Earlier ids ds first.val := by
  intro route a r out mem live point lt
  exact before mem live point (lt.trans_le le)

end VLean.K.History.Batch
