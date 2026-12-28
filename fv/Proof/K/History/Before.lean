import Proof.K.History.SourceView
import Proof.K.History.Temporary

/-! Interpretation of slot observations before the end of the batch.
The temporary context cannot supply types or values from a later rank. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission TermAdmission
open Core.Families (Context)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} (b : Batch key params log) (ids : Assignment)


/-- At an earlier cut a metadata lookup is required in the history
only if its owner is already published. A constructor and its parent
must be on the same side of the cut. For a fresh slot the arity can
come from the slot table itself. -/
structure Pending (Γ : Context) (arity : Nat → Nat)
    extends b.Metadata ids Γ (temporary Γ ids params log arity) where
  member : ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ b.events →
    (((81, i :: fields), (1 : F)) ∈ b.events ∨ ((84, i :: fields), (1 : F)) ∈ b.events) →
    (temporary Γ ids params log arity).2.universeCount ((b.localReader ids).slot i) = u.val

theorem reads_before (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) {arity : Nat → Nat} (tables : b.Pending ids Γ arity) :
    b.Reads ids Γ (temporary Γ ids params log arity) := by
  refine ⟨tables.toMetadata, temporary.forward, rfl, rfl, rfl, ?_,
    ok.publicSlots (b.localReader ids).slot _, ok.exprPrivacy, ?_, ?_, ?_, tables.member⟩
  · intro i pin
    by_cases typed : HasType Γ i
    · simp only [temporary, ite_eq_left typed] at pin ⊢
      exact Point.quotientKinds ok.reaches _ pin
    · simp only [temporary, ite_eq_right typed] at pin
      contradiction
  · intro i code rest read
    by_cases typed : HasType Γ ((b.localReader ids).slot i)
    · simp only [temporary, ite_eq_left typed]
      exact (b.published_kind layout setup ok read typed).1
    · simp only [temporary, ite_eq_right typed, b.code_at_index layout setup ids read]
  · intro i rest read
    by_cases typed : HasType Γ ((b.localReader ids).slot i)
    · simp only [temporary, ite_eq_left typed]
      exact (b.published_kind layout setup ok read typed).2.2 rfl
    · simp only [temporary, ite_eq_right typed, b.code_at_index layout setup ids read, beq_self_eq_true]
  · intro i cls elim sent
    by_cases typed : HasType Γ ((b.localReader ids).slot i)
    · simp only [temporary, ite_eq_left typed]
      exact b.published_natOp layout setup ok tables.names sent typed
    · simp only [temporary, ite_eq_right typed]
      exact b.class_at_index layout setup ids sent

end VLean.K.History.Batch
