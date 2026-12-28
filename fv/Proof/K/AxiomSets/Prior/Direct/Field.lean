import Proof.K.AxiomSets.Prior
import Proof.K.AxiomSets.Direct

/-! The constants of a constructor field in a direct family. The row that
answers bus 54 checks the field type, and the constructor row places the rank
of this check below the first rank of the block. A slot that is typed there
also ends there: a span that begins before the block and ends inside or after
it would meet the span of the block, and two spans that meet are equal. So
the field names only slots that are complete before the block begins. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace VLean.K.AxiomSets.Prior
open Swirl Core.Families Expressions JudgmentRouting
open Judgment.Normal (provider_of_request)
open Family.Constructors (ctorField rank_lt node_attributes bus_of_inventory buses)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {b : History.Batch key params log} {ids : History.Assignment} {owner first finish : F}

/-- A slot whose type is available before a staged span ends before this span. -/
theorem last_lt_of_span (checks : History.MemberChecks key)
    (span : ((59, [1, owner, first, finish]), (1 : F)) ∈ b.events) {id kind ty last rank : F}
    (available : Slot.Available b.events id kind ty last rank) (before : rank.val < first.val) :
    last.val < first.val := by
  have ordered := (Spans.staged_bounds b.evaluated checks.spans span).2.1
  have ends {block start : F} (other : ((59, [1, block, start, last]), (1 : F)) ∈ b.events)
      (early : start.val < first.val) : last.val < first.val := by
    by_contra late
    have same := (Spans.intersecting_agree b.evaluated checks.spans other span
      ⟨(early.trans ordered).le, Nat.le_of_not_gt late⟩).2.2.1
    exact absurd early (same ▸ Nat.lt_irrefl _)
  cases available with
  | atSlot same => exact same ▸ before
  | family _ _ other _ _ => exact ends other before
  | nested _ _ request lower _ =>
    obtain ⟨_, other, starts⟩ := History.Completed.span_of_stage_request b.evaluated checks.stages request
    exact ends other ((starts.trans_lt lower).trans before)

/-- The syntactic references of a closed term checked before a staged span. -/
theorem references_before_span (layout : History.Layout key) (scope : checkImportScope key = true)
    (checks : History.MemberChecks key)
    (span : ((59, [1, owner, first, finish]), (1 : F)) ∈ b.events) {x y rank : F}
    (lt : rank.val < first.val) (closed : ((b.reading ids).expr x).fvb = 0)
    (check : HasProvider key params b.w.publicValues b.w.traces b.events 18 [x, y, rank]) :
    TermAdmission.References (Prior b ids first.val) ((b.reading ids).expr x) := by
  have inv := layout.judgments
  have agrees : (b.localReader ids).Agrees b.w.traces b.events :=
    Arrays.agrees b.evaluated inv.levels inv.arrays (b.localReader ids)
  have leaves : Judgment.ReadsLeaves (b.reading ids) b.events :=
    b.evaluated.readsLeaves inv.expressions agrees
      (fun sent => Arrays.level_succ b.evaluated inv.levels sent)
  refine Rows.references_of_check inv scope b.evaluated agrees leaves ?_ ?_ lt closed check
  · intro id kind arity ty value hasValue ax last tail sent zero positive
    exact ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, rfl, sent, zero.trans_lt positive⟩
  · intro id arity ty at_ sent below
    have ranks := (Bool.and_eq_true_iff.mp inv.constants).2
    obtain ⟨_, provider⟩ := Judgment.Constants.declaration_rank b.evaluated ranks sent
    obtain ⟨kind, value, hasValue, ax, last, tail, record, available⟩ :=
      Slot.type_of_provider b.evaluated inv.declarations.types provider
    exact ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, rfl, record,
      last_lt_of_span checks span available below⟩

/-- **The field type.** All constants and all projection owners of a field
type belong to slots that end before the first rank of the block. -/
theorem field_references (layout : History.Layout key) (setup : History.Setup params log)
    (checks : History.Batch.PackageChecks key) (scope : checkImportScope key = true)
    (span : ((59, [1, owner, first, finish]), (1 : F)) ∈ b.events) {former ctor domain rank : F}
    (sent : ((54, [former, ctor, domain, rank]), (1 : F)) ∈ b.events)
    (early : (-1 + first + rank * -1).val < 2 ^ 28) :
    TermAdmission.References (Prior b ids first.val) (readExpr (b.localReader ids) b.w.traces domain) := by
  have set := checks.direct.direct.setting layout setup b ids
  have store := set.store
  have routing := Judgment.Routing.of_batch b.evaluated layout.judgments.judgments layout.judgments.ranks
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (bus_of_inventory set.checked (bus := 54) (members := [ctorField]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  simp only [ctorField, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl⟩ := message
  obtain ⟨_, fvb, _⟩ := node_attributes store live (id := 4) (start := 5) (by decide)
  rw [show cell r.cur (5 + 5) = 0 from live.poly (e := c 10) (by decide)] at fvb
  have before := rank_lt (live.natBound (col := 109) (by decide)) early
  obtain ⟨bound, checked⟩ := routing.ranked (bus := 18) (pre := [cell r.cur 4, cell r.cur 13])
    (by decide) (live.request (bus := 18) (message := [c 4, c 13, c 134]) (by decide))
  have lower := rank_lt bound
    (live.bound (s := ⟨c 3, k (-1) +ₑ c 109 +ₑ (c 134 *ₑ k (-1)), 135, 136⟩) (by decide) live.live)
  exact references_before_span layout scope checks.nested.members span (lower.trans before) fvb checked

end VLean.K.AxiomSets.Prior
