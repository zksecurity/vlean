import Proof.K.Point.Occurrence

/-! Construct a prefix of admitted points in rank order. Enumerate the
finite slot IDs seen on the buses at each rank. Order within one rank
does not matter for coverage. A declaration lookup can only require
strictly earlier point judgments. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl Core Core.Families Core.Admission Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Reading} {prior : List Declaration} {Γ : Context} {limit : Nat}
  {keep : List Declaration → Context → Prop}

/-- The induction may temporarily observe not-yet-published slots.
A point admission must replay in the actual earlier context before the
history is extended. -/
def JudgmentsBefore (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Reading) (Γ : Context)
    (limit : Nat) : Prop :=
  ∃ Δ : Context, Below key params pvs traces events d Δ limit ∧
    (∀ i, Fresh Γ i → Fresh Δ i) ∧
    ∀ {auth p}, PointStep auth Δ p (publishPoint Δ p) → PointStep auth Γ p (publishPoint Γ p)

theorem Below.before (h : Below key params pvs traces events d Γ limit) :
    JudgmentsBefore key params pvs traces events d Γ limit :=
  ⟨Γ, h, fun _ fresh => fresh, fun step => step⟩

/-- At a particular point we can reuse a previous publication, or
choose a fresh name and supply the strictly earlier judgments. The
circuit supplies the point rule and its closure premises in the latter
case. The caller can carry an invariant on the growing history. -/
def Ready (row : Occurrence key params events) (d : Reading) (pvs : List (Array F))
    (traces : List (Option Trace)) (prior : List Declaration) (Γ : Context)
    (keep : List Declaration → Context → Prop) : Prop :=
  row.Represented d prior ∨ ∃ name,
    let p := row.decl d name
    Fresh Γ p.index ∧ NewNames prior (.point p) ∧
    (p.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true) ∧
    JudgmentsBefore key params pvs traces events d Γ row.time ∧
    keep (.point p :: prior) (publishPoint Γ p)

variable {slot : J0.Digest → Nat}

theorem point_index {route : ExportCore.Route} {a : Air} {r : Frame} {out : List Event}
    (mem : a ∈ key.circuit.airs) (h : ExportCore.ActiveRow route a params r out events)
    (point : route.air ∈ [201,202,203,204]) (checks : Checks key)
    (batch : Batch key params pvs heights traces events) (name : ConLeche.Name) :
    (((Judgment.decoder key params events slot traces).reading traces).point route.air r name).index =
      slot (route.entry params r).address := by
  have routing := Judgment.Routing.of_batch batch checks.judgments checks.ranks
  by_cases ax : route.air = 201
  · have prem := Axiom.premises_of_provider checks.axiomRow routing mem h ax
    have read := Address.read_slot (fields := L.cols r.cur 22 23) batch prem.slot
    have addr := read.trans (prem.address.symm.trans (Axiom.provider_address h ax).symm)
    simp only [Reading.point, ite_eq_left ax]
    exact congrArg slot addr
  simp only [Reading.point, ite_eq_right ax]
  by_cases thm : route.air = 203
  · have req := h.theorem_admission_requests checks.theoremRow mem thm
    have read := Address.read_slot (fields := L.cols r.cur 31 23) batch req.slot
    have addr := read.trans (req.address.symm.trans (h.theorem_address thm).symm)
    rw [ite_eq_left thm]
    exact congrArg slot addr
  have body : Definition.IsAdmission route.air := by
    simpa [Definition.IsAdmission, ax, thm] using point
  have prem := Definition.premises_of_provider checks.definitionRow routing mem h body
  have read := Address.read_slot (fields := L.cols r.cur 31 23) batch prem.slot
  have addr := read.trans (prem.address.symm.trans (Definition.provider_address h body).symm)
  rw [ite_eq_right thm]
  exact congrArg slot addr

theorem Ready.extend {row : Occurrence key params events}
    (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (history : Admits prior Γ) (inv : keep prior Γ)
    (ready : Ready row ((Judgment.decoder key params events slot traces).reading traces)
      pvs traces prior Γ keep) :
    ∃ later Δ, List.IsSuffix prior later ∧ Admits later Δ ∧ keep later Δ ∧
      row.Represented ((Judgment.decoder key params events slot traces).reading traces) later := by
  rcases ready with old | ⟨name, fresh, names, auth, ih, next⟩
  · exact ⟨prior, Γ, List.suffix_refl _, history, inv, old⟩
  let p := row.decl ((Judgment.decoder key params events slot traces).reading traces) name
  unfold Occurrence.decl at fresh
  rw [point_index row.member row.active row.point checks batch name] at fresh
  obtain ⟨Δ, rows, unused, replay⟩ := ih
  have step : PointStep (fun q => q.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) q = true)
      Γ p (publishPoint Γ p) :=
    replay (row.active.pointStep checks batch row.member row.point rows (unused _ fresh) auth)
  refine ⟨.point p :: prior, publishPoint Γ p, List.suffix_cons _ _,
    .point history names step, next, p, List.mem_cons_self, ?_⟩
  have same : p.name = name := by
    simp only [p, Occurrence.decl, Reading.point, Reading.axiomPoint,
      Reading.theoremDecl, Reading.definitionPoint]
    split <;> first | rfl | split <;> rfl
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem InPrefix.weaken {later : List Declaration} (h : InPrefix key params events d prior limit)
    (inc : List.IsSuffix prior later) : InPrefix key params events d later limit :=
  inPrefix_iff.mpr fun x lt => (inPrefix_iff.mp h x lt).weaken inc.subset

/-- Fill all requested point slots of a single rank. The invariant
below that rank is retained while adding the different declarations. -/
private theorem fill (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (dEq : d = (Judgment.decoder key params events slot traces).reading traces)
    (n : Nat) (ids : List F)
    (ready : ∀ {ds Δ}, Admits ds Δ → keep ds Δ → InPrefix key params events d ds n →
      ∀ x : Occurrence key params events, x.time = n → Ready x d pvs traces ds Δ keep)
    (history : Admits prior Γ) (inv : keep prior Γ)
    (earlier : InPrefix key params events d prior n) :
    ∃ later Δ, List.IsSuffix prior later ∧ Admits later Δ ∧ keep later Δ ∧
      ∀ x : Occurrence key params events, x.time = n → x.id ∈ ids → x.Represented d later := by
  subst d
  induction ids with
  | nil => exact ⟨prior, Γ, List.suffix_refl _, history, inv, fun _ _ h => by contradiction⟩
  | cons i ids ih =>
    obtain ⟨past, ctx, grows, ok, stable, represented⟩ := ih
    by_cases found : ∃ x : Occurrence key params events, x.time = n ∧ x.id = i
    · obtain ⟨x, time, id⟩ := found
      have step := ready ok stable (earlier.weaken grows) x time
      obtain ⟨later, Δ, inc, h, k, rep⟩ := step.extend checks batch ok stable
      refine ⟨later, Δ, grows.trans inc, h, k, ?_⟩
      intro y same mem
      rcases List.mem_cons.mp mem with eq | old
      · exact rep.transfer ((x.agree y checks batch (id.trans eq.symm)).2 _)
      · exact (represented y same old).weaken inc.subset
    · refine ⟨past, ctx, grows, ok, stable, ?_⟩
      intro y same mem
      rcases List.mem_cons.mp mem with eq | old
      · exact (found ⟨y, same, eq⟩).elim
      · exact represented y same old

/-- Build the ordinary declarations up to the requested cutoff from
the point rules. Each new declaration uses strictly earlier judgments.
The input history remains a suffix in the newest-first representation. -/
theorem build (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (dEq : d = (Judgment.decoder key params events slot traces).reading traces)
    (history : Admits prior Γ) (inv : keep prior Γ)
    (ready : ∀ {ds Δ}, Admits ds Δ → keep ds Δ → ∀ x : Occurrence key params events,
      x.time < limit → InPrefix key params events d ds x.time → Ready x d pvs traces ds Δ keep) :
    ∃ later Δ, List.IsSuffix prior later ∧ Admits later Δ ∧ keep later Δ ∧
      InPrefix key params events d later limit := by
  induction limit with
  | zero =>
    exact ⟨_, _, List.suffix_refl _, history, inv, inPrefix_iff.mpr fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    obtain ⟨past, ctx, grows, ok, stable, before⟩ :=
      ih (fun h k x lt => ready h k x (Nat.lt_succ_of_lt lt))
    obtain ⟨later, Δ, inc, h, k, current⟩ := fill checks batch dEq n (events.flatMap fun e => e.1.2)
      (fun h k earlier x eq => ready h k x (by omega) (eq.symm ▸ earlier)) ok stable before
    refine ⟨_, _, grows.trans inc, h, k, inPrefix_iff.mpr ?_⟩
    intro x lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with old | same
    · exact inPrefix_iff.mp (before.weaken inc) x old
    · exact current x same (x.id_mem checks batch)

end VLean.K.Point
