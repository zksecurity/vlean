import Proof.K.History.Before
import Proof.K.History.Judgments

/-! Interleave ordinary declarations with whole packages. Before a rank
used by an ordinary declaration, install the packages it can depend on.
All ordinary declarations of the same rank then use the earlier prefix. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core.Admission
open Core.Families (Context)
open ExportCore (Route ActiveRow)
open private fill from Proof.K.Point.Build

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  (b : Batch key params log) (ids : Assignment)
  {ds : List Declaration} {Γ : Context} {limit : Nat}

/-- Only an ordinary admission or the final judgment export requires
a complete interpretation of the earlier ranks. A rank inside a staged
package need not yet have the final public declarations of that package. -/
inductive Cut : Nat → Prop
  | point {route : Route} {a : Air} {r : Frame} {out : List Event}
      (member : a ∈ key.circuit.airs) (live : ActiveRow route a params r out b.events)
      (selected : route.air ∈ [201,202,203,204]) : Cut (Point.rank route.air r).val
  | full : Cut (2 ^ 28)

def StableBlocks (ds : List Declaration) (limit : Nat) : Prop :=
  ∀ {later Δ}, List.IsSuffix ds later → Admitted ids log later Δ → b.Blocks ids Δ limit

/-- The package step may extend the history only after all ordinary
declarations below the cutoff have been accounted for. -/
def Packages : Prop :=
  ∀ {ds Γ n}, b.Cut n → Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds n → ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧
      b.StableBlocks ids later n

/-- Separate environment observations from the admission and judgment
derivations. The latter are constructed from rows and earlier imports. -/
structure Authorizes : Prop where
  fresh : ∀ {ds Γ} {route : Route} {a : Air} {r : Frame} {out : List Event},
    a ∈ key.circuit.airs → ActiveRow route a params r out b.events →
    route.air ∈ [201,202,203,204] →
    Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds (Point.rank route.air r).val → b.Blocks ids Γ (Point.rank route.air r).val →
    let q := (b.reading ids).point route.air r (ids.name (ids.slot (route.entry params r).address))
    Fresh Γ q.index →
      (q.name ∈ Reserved.protectedNames →
        Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) q = true) ∧
      ids.keep (.point q :: ds) (publishPoint Γ q)

/-- Reuse the same table readings for point, quotient, nested and final
judgment checks. Unpublished slots do not require a declaration. -/
structure Conditions : Prop extends b.Authorizes ids where
  pending : ∀ {ds Γ}, Admitted ids log ds Γ → Supplies ids log ds b.events →
    ∃ arity, b.Pending ids Γ arity

theorem judgments_before (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (before : b.Earlier ids ds limit) (packages : b.Blocks ids Γ limit)
    (pending : ∃ arity, b.Pending ids Γ arity) :
    Point.JudgmentsBefore key params b.w.publicValues b.w.traces b.events (b.reading ids) Γ limit := by
  obtain ⟨arity, tables⟩ := pending
  have reads := b.reads_before ids layout setup ok tables
  exact ⟨_, b.below ids layout setup ok imports before packages reads,
    fun _ fresh => fresh, fun step => temporary.pointStep (closed_of_admits ok.reaches) step⟩

private theorem next (layout : Layout key) (setup : Setup params log)
    (conditions : b.Conditions ids) (install : b.Packages ids)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (before : b.Earlier ids ds limit) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ b.Earlier ids later (limit + 1) := by
  by_cases used : ∃ x : Point.Occurrence key params b.events, x.time = limit
  · obtain ⟨x, rfl⟩ := used
    have cut : b.Cut x.time := .point x.member x.active x.point
    obtain ⟨past, ctx, grows, current, available⟩ := install cut ok imports before
    let invariant := fun later Δ => ids.keep later Δ ∧ List.IsSuffix past later
    let stable := fun later Δ =>
      Point.Recorded log (Judgment.references log ids.slot) ids.name later ∧ invariant later Δ
    have offer : ∀ {prior Δ}, Admits prior Δ → stable prior Δ → b.Earlier ids prior x.time →
        ∀ y : Point.Occurrence key params b.events, y.time = x.time →
          Point.Ready y (b.reading ids) b.w.publicValues b.w.traces prior Δ stable := by
      intro prior Δ reaches state earlier y time
      have valid : Admitted ids log prior Δ := ⟨reaches, state.1, state.2.1⟩
      have supply : Supplies ids log prior b.events := imports.extend (grows.trans state.2.2)
      have packages : b.Blocks ids Δ y.time := time.symm ▸ available state.2.2 valid
      have pre : b.Earlier ids prior y.time := time.symm ▸ earlier
      refine state.1.ready (keep := invariant) reaches ids.distinct ids.labels setup.good y
        (Point.binding_of_row layout.points b.evaluated layout.terms layout.addresses b.logged
          (b.store ids layout setup) y.member y.active y.point) ?_
      intro q fresh
      obtain ⟨auth, keep⟩ := conditions.fresh y.member y.active y.point valid supply pre packages fresh
      exact ⟨auth, b.judgments_before ids layout setup valid supply pre packages (conditions.pending valid supply),
        keep, state.2.2.trans (List.suffix_cons _ _)⟩
    obtain ⟨later, Δ, inc, h, k, represented⟩ := fill (keep := stable) layout.points b.evaluated
      (slot := ids.slot) rfl x.time (b.events.flatMap fun e => e.1.2) offer current.reaches
      ⟨current.recorded, current.invariant, List.suffix_refl _⟩ (Point.InPrefix.weaken before grows)
    refine ⟨_, _, grows.trans inc, ⟨h, k.1, k.2.1⟩, Point.inPrefix_iff.mpr ?_⟩
    intro y lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with old | same
    · exact Point.inPrefix_iff.mp (Point.InPrefix.weaken before (grows.trans inc)) y old
    · exact represented y same (y.id_mem layout.points b.evaluated)
  · refine ⟨_, _, List.suffix_refl _, ok, Point.inPrefix_iff.mpr ?_⟩
    intro x lt
    exact Point.inPrefix_iff.mp before x
      (lt_of_le_of_ne (Nat.le_of_lt_succ lt) fun eq => used ⟨x, eq⟩)

theorem earlier (layout : Layout key) (setup : Setup params log)
    (conditions : b.Conditions ids) (install : b.Packages ids)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ b.Earlier ids later limit := by
  induction limit with
  | zero =>
    exact ⟨_, _, List.suffix_refl _, ok,
      Point.inPrefix_iff.mpr fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    obtain ⟨past, ctx, inc, admitted, before⟩ := ih
    obtain ⟨later, Δ, grows, valid, covered⟩ :=
      b.next ids layout setup conditions install admitted (imports.extend inc) before
    exact ⟨_, _, inc.trans grows, valid, covered⟩

theorem prepare (layout : Layout key) (setup : Setup params log)
    (conditions : b.Conditions ids) (install : b.Packages ids)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events) (cut : b.Cut limit) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧
      b.Earlier ids later limit ∧ b.StableBlocks ids later limit := by
  obtain ⟨past, ctx, inc, admitted, before⟩ :=
    b.earlier ids (limit := limit) layout setup conditions install ok imports
  obtain ⟨later, Δ, grows, valid, blocks⟩ := install cut admitted (imports.extend inc) before
  exact ⟨_, _, inc.trans grows, valid, Point.InPrefix.weaken before grows, blocks⟩

end VLean.K.History.Batch
