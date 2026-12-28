import Proof.K.History.Tables
import Proof.K.Nested.View.Stage

/-! Only the earlier declarations are visible to the source view. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission TermAdmission
open Core.Families (Context)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} (b : Batch key params log) {ids : Assignment}

/-- Both directions of the NatOp test at an earlier, typed slot. -/
theorem published_natOp (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (names : EndToEnd.Pins.Named params ids)
    {i cls elim : F} (sent : ((147, [i, cls, elim]), (1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.1.natOpClass ((b.localReader ids).slot i) = cls.val ∧
    Γ.1.eliminator ((b.localReader ids).slot i) = (elim != 0) := by
  let _ : NeZero Slot.Reserved.pinCount := ⟨by decide⟩
  have ops := layout.judgments.primitives
  have store := b.store ids layout setup
  constructor
  · by_cases zero : cls = 0
    · have pins : NatOp.AddressAgrees params ids.slot Γ.1 b.w.traces :=
        ⟨ok.primitive_of_names names.primitive, b.eliminator_kind layout setup ok⟩
      have classes : Shape.ReadsNatOp (b.localReader ids) Γ.1 b.events :=
        NatOp.readsNatOp_of_addresses b.evaluated ops setup.pins (fun i => congrFun store.slots i) pins
      by_cases h : Γ.1.natOpClass ((b.localReader ids).slot i) = 0
      · rw [zero, h]; rfl
      · exact (classes.natOpClass sent h).symm
    · have arithmetic := ok.arithmetic_of_names (params := params) (names 3) (names 4) names.primitive
      exact Judgment.Grouped.primitive_of_typed b.evaluated ops setup.pins store.slots arithmetic
        sent zero typed
  · obtain ⟨_, _, kind, _, read, _, flag⟩ := NatOp.record_of_request b.evaluated ops setup.pins sent
    have lookup := Slot.unit_slot_of_read b.evaluated layout.judgments.declarations read
    rw [(b.published_kind layout setup ok lookup typed).2.1, flag]
    apply Bool.eq_iff_iff.mpr
    simp [slotEliminator, NatOp.flagOf_ne_zero, or_assoc]

theorem sourceObservations (layout : Layout key) (setup : Setup params log)
    (ok : Admitted ids log ds Γ) (names : EndToEnd.Pins.Named params ids) :
    K.Nested.View.SourceObservations Γ (b.localReader ids) b.events where
  axiomSlot read typed := (b.published_kind layout setup ok read typed).1
  opaqueSlot read typed := (b.published_kind layout setup ok read typed).1
  definition read typed := (b.published_kind layout setup ok read typed).1
  inductiveSlot read typed := (b.published_kind layout setup ok read typed).2.2 rfl
  natOp sent typed := b.published_natOp layout setup ok names sent typed

end VLean.K.History.Batch
