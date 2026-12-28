import Proof.K.History.Before
import Proof.K.History.Judgments
import Proof.K.History.Available

/-! A single set of declaration observations suffices at intermediate ranks
and for exported judgments. On a slot without a published type, take the
universe count from its unique record. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl J0 Core.Admission TermAdmission
open Core.Families (Context)
open CoreSoundness.Locality (Kept)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {ds : List Declaration} {Γ : Context} {arity : Nat → Nat}

def RecordedCount (c : Nat) (u : F) : Prop :=
  ∃ i kind tail, (b.localReader ids).slot i = c ∧
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events

noncomputable def counts (c : Nat) : Nat :=
  @dite Nat (∃ u, b.RecordedCount ids c u) (Classical.propDecidable _)
    (fun h => h.choose.val) (fun _ => 0)

theorem count_of_record {c : Nat} {u : F} (found : b.RecordedCount ids c u)
    (unique : ∀ v, b.RecordedCount ids c v → v = u) : b.counts ids c = u.val := by
  have yes : ∃ v, b.RecordedCount ids c v := ⟨u, found⟩
  rw [counts, dite_eq_left yes]
  exact congrArg Fin.val (unique _ yes.choose_spec)

theorem count_of_slot (injective : Function.Injective (b.localReader ids).slot)
    {i kind u : F} {tail : List F}
    (read : ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events) :
    b.counts ids ((b.localReader ids).slot i) = u.val := by
  refine b.count_of_record ids ⟨i, kind, tail, rfl, read⟩ ?_
  rintro v ⟨j, k, rest, same, other⟩
  have eq := injective same
  subst j
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  have fields := Stores.lookup_agree b.evaluated.decoded b.evaluated.stores
    b.evaluated.evaluation balance ext (by decide) other read
  exact (List.cons.inj (List.cons.inj fields).2).1

/-- Only records at published indices require agreement with the history. -/
structure Observed (ids : Assignment) (Γ : Context) : Prop where
  metadata : b.Metadata ids Γ (temporary Γ ids params log (b.counts ids))
  member : ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events →
    (((81, i :: fields), (1 : F)) ∈ b.events ∨ ((84, i :: fields), (1 : F)) ∈ b.events) →
    HasType Γ ((b.localReader ids).slot i) → Γ.2.universeCount ((b.localReader ids).slot i) = u.val

theorem pending_of_observed (injective : Function.Injective (b.localReader ids).slot)
    (obs : b.Observed ids Γ) : b.Pending ids Γ (b.counts ids) := by
  refine ⟨obs.metadata, ?_⟩
  intro i kind u tail fields read data
  by_cases typed : HasType Γ ((b.localReader ids).slot i)
  · simpa only [temporary, ite_eq_left typed] using obs.member read data typed
  · simpa only [temporary, ite_eq_right typed] using b.count_of_slot ids injective read

/-- At the final cut every expression in this batch refers only to
published slots, so the four judgments replay in the admitted context. -/
theorem below_at_end (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds (2 ^ 28)) (members : b.Members ids ds (2 ^ 28))
    (packages : b.Blocks ids Γ (2 ^ 28)) (pending : b.Pending ids Γ arity) :
    Point.Below key params b.w.publicValues b.w.traces b.events (b.reading ids) Γ (2 ^ 28) := by
  have rows := b.below ids layout setup ok imports points packages
    (b.reads_before ids layout setup ok pending)
  have held : ∀ x, Kept (HasType Γ) ((b.reading ids).expr x) :=
    kept_expr b.evaluated layout.judgments.expressions layout.exprSlots
      (b.typed_at_end layout setup arities ok imports points members)
  have closed := temporary.closed (ids := ids) (params := params) (log := log) (arity := arity)
    (closed_of_admits ok.reaches)
  constructor
  · intro x y k lt provider
    exact (Locality.replayChecked closed temporary.backward
      (f := .check _ _) (rows.check lt provider) (held x)).2
  · intro x y k lt provider
    exact (Locality.replayChecked closed temporary.backward
      (f := .infer _ _) (rows.infer lt provider) (held x)).2
  · intro x y k lt provider
    exact (Locality.replayChecked closed temporary.backward
      (f := .red _ _) (rows.red lt provider) (held x)).2
  · intro x y k mode lt provider
    exact (Locality.replayChecked closed temporary.backward
      (f := .defeq _ _ mode) (rows.defeq (mode := mode) lt provider) ⟨held x, held y⟩).2

end VLean.K.History.Batch
