import Proof.K.Judgment.Grouped.Classify
import Proof.K.Judgment.Normal

/-! The ranked premises that the DefEq members of AIR 234 attach to their
sides: optional DefEq, NatSafe where the guard needs it, and Normal at
stage 2. Each premise is a unit request of the row at a strictly smaller
rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (natural)
open Normal (Active record tagTests)
open Stuck (child OptionalRed)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

theorem below_of_lt {reading : Point.Reading} {large small : Nat}
    (h : Point.Below key params pvs traces events reading Γ large) (lt : small < large) :
    Point.Below key params pvs traces events reading Γ small :=
  ⟨fun s => h.check (s.trans lt), fun s => h.infer (s.trans lt),
    fun s => h.red (s.trans lt), fun s => h.defeq (s.trans lt)⟩

/-- A Boolean field read as a gate column. -/
theorem flag_of (h : Active params events m r) {field gate : Nat}
    (bool : Stuck.boolPoly m.selector field ∈ m.zeros)
    (same : LevelNorm.eq m.selector field (c gate) ∈ m.zeros) :
    ∃ flag : Bool, cell r.cur gate = if flag then 1 else 0 := by
  obtain ⟨flag, bit⟩ := Stuck.bit h bool
  have copy : cell r.cur field = cell r.cur gate := h.column (rhs := c gate) same
  exact ⟨flag, copy ▸ bit⟩

/-- The DefEq premise of an optional site, in the mode of its flag. -/
theorem optional_defeq (h : Active params events m r)
    (routing : Routing key params pvs traces events)
    {site : OptionalRed} {parent strictCol : Nat} {strict : Bool}
    (test : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros)
    (read : equalRequest site m.selector strictCol ∈ m.reads)
    (own : natural m.selector parent ∈ m.splits)
    (split : site.split m.selector parent ∈ m.splits)
    (flag : cell r.cur strictCol = if strict then 1 else 0)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur parent).val) :
    readExpr d traces (cell r.cur site.input) ≠ readExpr d traces (cell r.cur site.output) →
      DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur site.input))
        (readExpr d traces (cell r.cur site.output)) strict := by
  intro different
  rcases optional_gate h test with ⟨same, _⟩ | ⟨_, active⟩
  · exact (different (congrArg (readExpr d traces) same)).elim
  · have sent : ((21, [cell r.cur site.input, cell r.cur site.output, cell r.cur strictCol,
        cell r.cur site.rank]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := site.gate) (bus := 21)
        (msg := [c site.input, c site.output, c strictCol, c site.rank]) read active
    rw [flag] at sent
    obtain ⟨bound, supplies⟩ := routing.ranked (bus := 21)
      (pre := [cell r.cur site.input, cell r.cur site.output, if strict then 1 else 0])
      (by decide) sent
    have on : total params r (c m.selector *ₑ site.gate) = 1 := by
      simp only [total, h.live, active, Fin.one_mul]
    exact earlier.defeq (Stuck.smaller h own split on bound) supplies

/-- `Rule::safe_premise`: NatSafe evidence, or equal identifiers where the
guard does not need it. -/
theorem safe_premise (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (safes : checkNatSafe key = true) (ranges : Normal.checkStuckRanks key = true)
    {site : OptionalRed} {parent : Nat} {need : Swirl.Expr} {needed : Prop}
    (test : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros)
    (read : safeRequest site m.selector ∈ m.reads)
    (required : safeNeed site m.selector need ∈ m.zeros)
    (own : natural m.selector parent ∈ m.splits)
    (split : site.split m.selector parent ∈ m.splits)
    (sound : needed → total params r need = 1)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ
      (cell r.cur parent).val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur parent).val) :
    safePremise (Recursive.NatSafe (Recursive.Full Γ.1 Γ.2))
      (readExpr d traces (cell r.cur site.input)) (readExpr d traces (cell r.cur site.output))
      needed := by
  rcases optional_gate h test with ⟨same, off⟩ | ⟨_, active⟩
  · refine .inr ⟨congrArg (readExpr d traces) same, fun holds => ?_⟩
    have zero := Stuck.gated_zero h (gate := need) (e := site.gate -ₑ k 1) required
      (sound holds)
    simp only [total] at zero
    rw [off] at zero
    exact absurd zero (by decide)
  · have sent : ((149, [cell r.cur site.input, cell r.cur site.output, cell r.cur site.rank]),
        (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := site.gate) (bus := 149)
        (msg := [c site.input, c site.output, c site.rank]) read active
    have on : total params r (c m.selector *ₑ site.gate) = 1 := by
      simp only [total, h.live, active, Fin.one_mul]
    have lt := Stuck.smaller h own split on (safe_rank store safes sent)
    exact .inl (safe_step store safes routing ranges sent (below_of_lt earlier lt)
      (fun smaller req => stuckEarlier (smaller.trans lt) req))

/-- A Normal premise at stage 2 under an enabled gate. -/
theorem normal_premise (h : Active params events m r)
    (store : Store key params pvs heights traces events d)
    (normalRows : Normal.checkInventory key = true)
    {gate : Swirl.Expr} {subject rank parent : Nat}
    (read : normalRequest m.selector gate subject rank ∈ m.reads)
    (own : natural m.selector parent ∈ m.splits)
    (split : child (c m.selector *ₑ gate) parent rank ∈ m.splits)
    (enabled : total params r gate = 1)
    (normals : Normal.Below (d.reading traces) Γ events (cell r.cur parent).val) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur subject)) 2 := by
  have sent : ((155, [cell r.cur subject, 2, cell r.cur rank]), (1 : F)) ∈ events :=
    Stuck.gated_request h (gate := gate) (bus := 155) (msg := [c subject, k 2, c rank])
      read enabled
  have on : total params r (c m.selector *ₑ gate) = 1 := by
    simp only [total, h.live, enabled, Fin.one_mul]
  exact normals (Stuck.smaller h own split on (Normal.rank_bound store.batch normalRows sent))
    sent

/-- The indicator of a subject without free variables. -/
theorem closed_test (h : Active params events m r)
    (store : Store key params pvs heights traces events d) {subject bit : Nat}
    (sent : record m.selector 3 subject 9 ∈ m.reads)
    (test : ∀ e ∈ tagTests m.selector (c (subject+6)) bit (bit+1), e ∈ m.zeros) :
    cell r.cur bit = if (readExpr d traces (cell r.cur subject)).fvb = 0 then 1 else 0 := by
  have indicator := h.test test
  have bound := (store.batch.unit_attributes store.expressions store.agrees
    (h.expr sent).fields).2.1
  simp only [total] at indicator
  rw [indicator, bound]
  by_cases zero : cell r.cur (subject+6) = 0 <;> simp [zero]

end VLean.K.Judgment.Grouped
