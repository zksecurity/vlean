import Proof.K.AxiomSets.Prior.Rows
import Proof.K.History.Installation

/-! Every constant and every projection owner in a checked admission row has
a slot record of a smaller rank in the same batch. The proof follows the
Check providers of the row. It does not use the admission history, which may
already contain the row's own slot, or slots declared later in this batch. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Core.Families Expressions JudgmentRouting
open ExportCore (ActiveRow)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}

/-- The slot `i` has a record in this batch with final rank below `limit`.
An import has final rank zero, so it is included at every positive cut. -/
def Prior (b : History.Batch key params log) (ids : History.Assignment) (limit i : Nat) : Prop :=
  ∃ (id kind arity ty value hasValue ax last : F) (tail : List F),
    (b.localReader ids).slot id = i ∧
    ((7, id :: kind :: arity :: ty :: value :: hasValue :: ax :: last :: tail), (1 : F)) ∈ b.events ∧
    last.val < limit

namespace Prior

variable {b : History.Batch key params log} {ids : History.Assignment} {limit n : Nat}

theorem mono {i : Nat} (h : Prior b ids n i) (le : n ≤ limit) : Prior b ids limit i := by
  obtain ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, slot, sent, lt⟩ := h
  exact ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, slot, sent, lt.trans_le le⟩

/-- A type read below an admission cut belongs to a slot that is complete
below this cut, since no package is only partially admitted there. -/
theorem of_type (layout : History.Layout key) (checks : History.MemberChecks key)
    (cut : b.Cut limit) {id arity ty k : F}
    (sent : ((24, [id, arity, ty, k]), (1 : F)) ∈ b.events) (lt : k.val < limit) :
    Prior b ids limit ((b.localReader ids).slot id) := by
  have inv := layout.judgments
  have ranks := (Bool.and_eq_true_iff.mp inv.constants).2
  obtain ⟨_, provider⟩ := Judgment.Constants.declaration_rank b.evaluated ranks sent
  obtain ⟨kind, value, hasValue, ax, last, tail, record, available⟩ :=
    Slot.type_of_provider b.evaluated inv.declarations.types provider
  exact ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, rfl, record,
    cut.last_lt_of_available b checks.points checks.stages checks.spans available lt⟩

/-- The syntactic references of any closed term checked below a cut. -/
theorem references_of_check (layout : History.Layout key) (scope : checkImportScope key = true)
    (checks : History.MemberChecks key) (cut : b.Cut limit) {x y k : F} (lt : k.val < limit)
    (closed : ((b.reading ids).expr x).fvb = 0)
    (check : HasProvider key params b.w.publicValues b.w.traces b.events 18 [x, y, k]) :
    TermAdmission.References (Prior b ids limit) ((b.reading ids).expr x) := by
  have inv := layout.judgments
  have agrees : (b.localReader ids).Agrees b.w.traces b.events :=
    Arrays.agrees b.evaluated inv.levels inv.arrays (b.localReader ids)
  have leaves : Judgment.ReadsLeaves (b.reading ids) b.events :=
    b.evaluated.readsLeaves inv.expressions agrees
      (fun sent => Arrays.level_succ b.evaluated inv.levels sent)
  refine Rows.references_of_check inv scope b.evaluated agrees leaves ?_
    (fun sent below => of_type layout checks cut sent below) lt closed check
  intro id kind arity ty value hasValue ax last tail sent zero positive
  exact ⟨id, kind, arity, ty, value, hasValue, ax, last, tail, rfl, sent, zero.trans_lt positive⟩

end Prior

variable {b : History.Batch key params log} {ids : History.Assignment}
  {route : ExportCore.Route} {a : Air} {r : Frame} {out : List Event} {name : ConLeche.Name}

/-- The premises of an admission row on its own type and body. -/
private theorem row_checks (layout : History.Layout key) (member : a ∈ key.circuit.airs)
    (row : ActiveRow route a params r out b.events) (selected : route.air ∈ [201,202,203,204]) :
    let q := (b.reading ids).point route.air r name
    let Checked (e : VLean.Expr) := ∃ x y k : F, e = (b.reading ids).expr x ∧ e.fvb = 0 ∧
      k.val < (Point.rank route.air r).val ∧
      HasProvider key params b.w.publicValues b.w.traces b.events 18 [x, y, k]
    Checked q.type ∧ ∀ v, q.value.body? = some v → Checked v := by
  have inv := layout.points
  have batch := b.evaluated
  have routing := Judgment.Routing.of_batch batch inv.judgments inv.ranks
  have agrees : (b.localReader ids).Agrees b.w.traces b.events :=
    Arrays.agrees batch inv.levels inv.arrays (b.localReader ids)
  obtain ⟨_, balance, boundary⟩ := batch.balance
  by_cases ax : route.air = 201
  · have premises := Point.Axiom.premises_of_provider inv.axiomRow routing member row ax
    have closed := Point.Axiom.type_closed inv.slots inv.expressions batch agrees premises
    simp only [Point.Reading.point, Point.rank, ite_eq_left ax]
    exact ⟨⟨_, _, _, rfl, closed.1, premises.typeCheck.1, premises.typeCheck.2⟩,
      fun _ eq => nomatch eq⟩
  by_cases thm : route.air = 203
  · have req := row.theorem_admission_requests inv.theoremRow member thm
    have providers := req.judgment_providers batch.decoded inv.judgments
      batch.evaluation balance boundary
    have descent := (row.theorem_admission_rank_descent inv.theoremRow inv.parent
      inv.ranks member thm batch.bounds providers.matched).2
    have closed := req.closed batch inv.slots inv.expressions agrees
    simp only [Point.Reading.point, Point.rank, ite_eq_right ax, ite_eq_left thm]
    refine ⟨⟨_, _, _, rfl, closed.1.1, descent.typeCheck, providers.typeCheck⟩, ?_⟩
    intro proof eq
    cases Option.some.inj eq
    exact ⟨_, _, _, rfl, closed.2.1, descent.proofCheck, providers.proofCheck⟩
  · have admission : Point.Definition.IsAdmission route.air := by
      simpa [Point.Definition.IsAdmission, ax, thm] using selected
    have premises := Point.Definition.premises_of_provider inv.definitionRow routing member row
      admission
    obtain ⟨typeClosed, bodyClosed⟩ := Slot.theorem_slot_closed
      (Generated.decodeCheckedKernel_iff.mp batch.decoded).1 inv.slots batch.evaluation balance
      boundary batch.bounds (batch.slotReading inv.expressions agrees) premises.slot
      premises.hasValue
    simp only [Point.Reading.point, Point.rank, ite_eq_right ax, ite_eq_right thm]
    refine ⟨⟨_, _, _, rfl, (typeClosed _ rfl).1, premises.typeCheck.1, premises.typeCheck.2⟩, ?_⟩
    intro body eq
    have same : (b.reading ids).expr (cell r.cur 34) = body := by
      by_cases transparent : route.air = 202 <;>
        simpa [Point.Reading.definitionPoint, transparent, Core.Admission.PointValue.body?] using eq
    subst same
    exact ⟨_, _, _, rfl, (bodyClosed _ rfl).1, premises.bodyCheck.1, premises.bodyCheck.2⟩

/-- All references in the type and in the body of an admission row have a
slot record of smaller rank, or of rank zero for an import. The slot of the
row itself may already be typed in the history. -/
theorem point_references_prior (layout : History.Layout key)
    (scope : Prior.checkImportScope key = true) (checks : History.Batch.PackageChecks key)
    (member : a ∈ key.circuit.airs) (row : ActiveRow route a params r out b.events)
    (selected : route.air ∈ [201,202,203,204]) :
    let q := (b.reading ids).point route.air r name
    let limit := (Point.rank route.air r).val
    TermAdmission.References (Prior b ids limit) q.type ∧
      ∀ v, q.value.body? = some v → TermAdmission.References (Prior b ids limit) v := by
  have members := checks.nested.members
  have cut : b.Cut (Point.rank route.air r).val := .point member row selected
  obtain ⟨type, body⟩ := row_checks (ids := ids) (name := name) layout member row selected
  refine ⟨?_, fun v present => ?_⟩
  · obtain ⟨x, y, k, eq, closed, lt, check⟩ := type
    rw [eq] at closed ⊢
    exact Prior.references_of_check layout scope members cut lt closed check
  · obtain ⟨x, y, k, eq, closed, lt, check⟩ := body v present
    rw [eq] at closed ⊢
    exact Prior.references_of_check layout scope members cut lt closed check

end VLean.K.AxiomSets
