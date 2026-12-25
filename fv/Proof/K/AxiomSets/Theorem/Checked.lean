import Proof.K.Point.Active
import Proof.K.History.Locality.Family.Judgments
import Proof.Families.PrefixReferences

/-! The term checks of an admission row. They do not mention the slot of
the declaration, so they hold whether or not the slot is already typed.
In particular a second proof of an installed theorem is still checked. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Core Core.Families Core.Admission Expressions
open CoreSoundness.Locality (Kept)
open History.Locality (Transfer)

/-- All premises of the point rule except for freshness and authentication. -/
structure PointChecked (Γ : Context) (q : Core.Admission.Point) : Prop where
  closed : Closed q.universes q.type
  sorted : ∃ u, HasSort Γ q.type u ∧ ∀ proof, q.value = .theoremDecl proof → u.isZero = true
  body : ∀ v, q.value.body? = some v → Closed q.universes v ∧
    ∃ inferred, Check Γ.1 Γ.2 v inferred ∧ Converts Γ inferred q.type

variable {Γ Δ : Context} {q : Core.Admission.Point} {keep : Nat → Prop}
  {auth : Core.Admission.Point → Prop}

theorem PointChecked.step (h : PointChecked Γ q) (fresh : Fresh Γ q.index) (authentic : auth q) :
    PointStep auth Γ q (publishPoint Γ q) := by
  obtain ⟨u, formation, prop⟩ := h.sorted
  exact .admit fresh authentic h.closed u formation h.body prop

/-- Freshness in the source is not used by the replay of the checks. -/
theorem PointChecked.replay (h : PointChecked Γ q) (base : Transfer keep Γ Δ)
    (type : Kept keep q.type) (body : ∀ v, q.value.body? = some v → Kept keep v) :
    PointChecked Δ q := by
  obtain ⟨u, ⟨t, check, reduce⟩, prop⟩ := h.sorted
  obtain ⟨out, typed⟩ := base.check check type
  refine ⟨h.closed, ⟨u, ⟨t, typed, base.reduces reduce out⟩, prop⟩, fun v present => ?_⟩
  obtain ⟨scope, a, value, convert⟩ := h.body v present
  obtain ⟨kept, checked⟩ := base.check value (body v present)
  refine ⟨scope, a, checked, convert.imp id fun same => ?_⟩
  exact (History.Locality.replayChecked base.closed base.agree
    (f := .defeq a q.type false) same ⟨kept, type⟩).2

/-- A checked closed term mentions only typed slots of its context. -/
theorem PointChecked.typed (h : PointChecked Γ q)
    (known : ∀ i, TermAdmission.HasType Γ i → keep i) :
    Kept keep q.type ∧ ∀ v, q.value.body? = some v → Kept keep v := by
  obtain ⟨_, ⟨_, check, _⟩, _⟩ := h.sorted
  refine ⟨Families.closedCheckKept known check h.closed.1, fun v present => ?_⟩
  obtain ⟨scope, _, value, _⟩ := h.body v present
  exact Families.closedCheckKept known value scope.1

end VLean.K.AxiomSets

namespace VLean.K.ExportCore.ActiveRow
open Swirl Core Core.Families Core.Admission Expressions Point
open AxiomSets (PointChecked)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {route : Route} {a : Air} {r : Frame} {out : List Event}
  {Γ : Context} {slot : J0.Digest → Nat} {name : ConLeche.Name}

private theorem theorem_checked (inv : Point.Checks key)
    (batch : Batch key params pvs heights traces events) (member : a ∈ key.circuit.airs)
    (h : ActiveRow route a params r out events) (air : route.air = 203)
    (ih : Below key params pvs traces events
      ((Judgment.decoder key params events slot traces).reading traces) Γ (Ranks.parentRank r).val) :
    PointChecked Γ
      (((Judgment.decoder key params events slot traces).reading traces).theoremDecl r name) := by
  let d := Judgment.decoder key params events slot traces
  obtain ⟨_, balance, boundary⟩ := batch.balance
  have req := h.theorem_admission_requests inv.theoremRow member air
  have providers := req.judgment_providers batch.decoded inv.judgments
    batch.evaluation balance boundary
  have stores := req.store_rows batch.decoded batch.stores batch.evaluation balance boundary
  have descent := (h.theorem_admission_rank_descent inv.theoremRow inv.parent
    inv.ranks member air batch.bounds providers.matched).2
  have agrees : d.Agrees traces events := Arrays.agrees batch inv.levels inv.arrays d
  have closed := req.closed batch inv.slots inv.expressions agrees
  have levels := Levels.read_interprets batch.decoded batch.stores inv.levels
    batch.evaluation balance boundary
  have read := batch.readsSort d (fun found => (levels _ _ _ _ found).isZero_of_flag)
  obtain ⟨_, _, _, sortAt, tag, level⟩ := stores.sort
  obtain ⟨_, _, levelAt, zero⟩ := stores.level
  have sort := read.sort sortAt tag
  rw [level] at sort
  refine ⟨closed.1, ⟨(d.reading traces).level (cell r.cur 54),
    ⟨_, ih.check descent.typeCheck providers.typeCheck, ?_⟩,
    fun _ _ => read.zero levelAt zero⟩, ?_⟩
  · rw [← sort]
    rcases providers.typeReduction with ⟨_, same⟩ | ⟨on, _, provider⟩
    · exact .inl (congrArg (d.reading traces).expr same)
    · exact .inr (ih.red (descent.typeReduction on) provider)
  · intro proof eq
    cases Option.some.inj eq
    refine ⟨closed.2, _, ih.check descent.proofCheck providers.proofCheck, ?_⟩
    rcases providers.proofConversion with ⟨_, same⟩ | ⟨on, _, provider⟩
    · exact .inl (congrArg (d.reading traces).expr same)
    · exact .inr (ih.defeq (mode := false) (descent.proofConversion on) provider)

private theorem axiom_checked (inv : Point.Checks key)
    (batch : Batch key params pvs heights traces events) (member : a ∈ key.circuit.airs)
    (h : ActiveRow route a params r out events) (air : route.air = 201)
    (ih : Below key params pvs traces events
      ((Judgment.decoder key params events slot traces).reading traces) Γ (Axiom.parentRank r).val) :
    PointChecked Γ
      (((Judgment.decoder key params events slot traces).reading traces).axiomPoint r name) := by
  let d := Judgment.decoder key params events slot traces
  let read := d.reading traces
  have premises := Point.Axiom.premises_of_provider inv.axiomRow
    (Judgment.Routing.of_batch batch inv.judgments inv.ranks) member h air
  have agrees : d.Agrees traces events := Arrays.agrees batch inv.levels inv.arrays d
  have closed := Point.Axiom.type_closed inv.slots inv.expressions batch agrees premises
  obtain ⟨_, trace, j, found⟩ := batch.lookupExpr (id := cell r.cur 52)
    (fields := L.cols r.cur 53 8) premises.sort
  have kind := Option.some.inj (fields_cell (offset := 0) found (by change 0 < 8; decide))
  have level := Option.some.inj (fields_cell (offset := 1) found (by change 1 < 8; decide))
  change cell r.cur 54 = cell (frameAt trace #[] j).cur 10 at level
  have sort := batch.read_sort d found (kind.symm.trans premises.sortKind)
  rw [← level, premises.sortLevel] at sort
  refine ⟨closed, ⟨read.level (cell r.cur 45),
    ⟨_, ih.check premises.typeCheck.1 premises.typeCheck.2, ?_⟩, fun _ eq => nomatch eq⟩,
    fun _ eq => nomatch eq⟩
  change Reduces Γ (readExpr d traces (cell r.cur 1)) (.sort (d.readLevel (cell r.cur 45)))
  rw [← sort]
  rcases premises.typeReduction with ⟨_, same⟩ | ⟨_, _, lt, reduced⟩
  · exact .inl (congrArg read.expr same)
  · exact .inr (ih.red lt reduced)

private theorem definition_checked (inv : Point.Checks key)
    (batch : Batch key params pvs heights traces events) (member : a ∈ key.circuit.airs)
    (h : ActiveRow route a params r out events) (air : Definition.IsAdmission route.air)
    (ih : Below key params pvs traces events
      ((Judgment.decoder key params events slot traces).reading traces) Γ (Ranks.parentRank r).val) :
    PointChecked Γ
      (((Judgment.decoder key params events slot traces).reading traces).definitionPoint
        route.air r name) := by
  let d := Judgment.decoder key params events slot traces
  let read := d.reading traces
  have premises := Point.Definition.premises_of_provider inv.definitionRow
    (Judgment.Routing.of_batch batch inv.judgments inv.ranks) member h air
  have agrees : d.Agrees traces events := Arrays.agrees batch inv.levels inv.arrays d
  obtain ⟨_, balance, boundary⟩ := batch.balance
  obtain ⟨typeClosed, bodyClosed⟩ := Slot.theorem_slot_closed
    (Generated.decodeCheckedKernel_iff.mp batch.decoded).1 inv.slots batch.evaluation balance boundary
    batch.bounds (batch.slotReading inv.expressions agrees) premises.slot premises.hasValue
  obtain ⟨_, trace, j, found⟩ := batch.lookupExpr (id := cell r.cur 61)
    (fields := L.cols r.cur 62 8) premises.sort
  have kind := Option.some.inj (fields_cell (offset := 0) found (by change 0 < 8; decide))
  have level := Option.some.inj (fields_cell (offset := 1) found (by change 1 < 8; decide))
  change cell r.cur 63 = cell (frameAt trace #[] j).cur 10 at level
  have sort := batch.read_sort d found (kind.symm.trans premises.sortKind)
  rw [← level, premises.sortLevel] at sort
  refine ⟨typeClosed _ rfl, ⟨read.level (cell r.cur 54),
    ⟨_, ih.check premises.typeCheck.1 premises.typeCheck.2, ?_⟩, ?_⟩, ?_⟩
  · change Reduces Γ (readExpr d traces (cell r.cur 1)) (.sort (d.readLevel (cell r.cur 54)))
    rw [← sort]
    rcases premises.typeReduction with ⟨_, same⟩ | ⟨_, lt, reduced⟩
    · exact .inl (congrArg read.expr same)
    · exact .inr (ih.red lt reduced)
  · intro proof eq
    by_cases transparent : route.air = 202 <;> simp [Reading.definitionPoint, transparent] at eq
  · intro body eq
    have same : read.expr (cell r.cur 34) = body := by
      by_cases transparent : route.air = 202 <;>
        simpa [Reading.definitionPoint, transparent, PointValue.body?] using eq
    subst same
    refine ⟨bodyClosed _ rfl, _, ih.check premises.bodyCheck.1 premises.bodyCheck.2, ?_⟩
    rcases premises.bodyConversion with ⟨_, same⟩ | ⟨_, lt, converted⟩
    · exact .inl (congrArg read.expr same)
    · exact .inr (ih.defeq (mode := false) lt converted)

/-- Every live admission row checks its own type and body, using only
judgments of smaller rank. The slot may already have a declaration. -/
theorem point_checked (inv : Point.Checks key)
    (batch : Batch key params pvs heights traces events) (member : a ∈ key.circuit.airs)
    (h : ActiveRow route a params r out events) (air : route.air ∈ [201,202,203,204])
    (ih : Below key params pvs traces events
      ((Judgment.decoder key params events slot traces).reading traces) Γ (rank route.air r).val) :
    PointChecked Γ
      (((Judgment.decoder key params events slot traces).reading traces).point route.air r name) := by
  by_cases ax : route.air = 201
  · simp only [Reading.point, rank, ite_eq_left ax] at ih ⊢
    exact h.axiom_checked inv batch member ax ih
  simp only [Reading.point, rank, ite_eq_right ax] at ih ⊢
  by_cases thm : route.air = 203
  · simp only [ite_eq_left thm]
    exact h.theorem_checked inv batch member thm ih
  simp only [ite_eq_right thm]
  exact h.definition_checked inv batch member
    (by simpa [Definition.IsAdmission, ax, thm] using air) ih

end VLean.K.ExportCore.ActiveRow
