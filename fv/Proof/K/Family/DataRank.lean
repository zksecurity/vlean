import Proof.K.Family.DataRank.Request
import Proof.K.History.Available

/-! IndData and CtorData messages below a cut describe declarations of the
admitted history. The slot request on the row of their provider has the
same rank, and a slot below the cut already has a published type. -/

set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open Family (DataRank.checkInventory DataRank.slot_of_data)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {ds : List Declaration} {Γ : Context} (b : Batch key params log) {ids : Assignment}
  {id np ni nc flag nf rank first : F}

private theorem data_typed {bus : Nat} {mid : List F} (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true) (checked : DataRank.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds first.val) (members : b.Members ids ds first.val)
    (data : bus = 84 ∨ bus = 85)
    (sent : ((bus, id :: (mid ++ [rank])), (1 : F)) ∈ b.events) (early : rank.val < first.val) :
    HasType Γ ((b.localReader ids).slot id) := by
  obtain ⟨_, _, _, _, _, _, slot⟩ := DataRank.slot_of_data b.evaluated checked data sent
  obtain ⟨_, typed⟩ := b.slot_published layout setup arities ok imports points members slot (.inr early)
  exact ⟨_, _, _, typed⟩

/-- The identifier of an IndData message with a rank before `first` has a
type in the admitted history. -/
theorem indData_typed (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true) (checked : DataRank.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds first.val) (members : b.Members ids ds first.val)
    (sent : ((84, [id, np, ni, nc, flag, rank]), (1 : F)) ∈ b.events) (early : rank.val < first.val) :
    HasType Γ ((b.localReader ids).slot id) :=
  b.data_typed (mid := [np, ni, nc, flag]) layout setup arities checked ok imports points members
    (.inl rfl) sent early

/-- The same for the identifier of a CtorData message. -/
theorem ctorData_typed (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true) (checked : DataRank.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds first.val) (members : b.Members ids ds first.val)
    (sent : ((85, [id, np, nf, rank]), (1 : F)) ∈ b.events) (early : rank.val < first.val) :
    HasType Γ ((b.localReader ids).slot id) :=
  b.data_typed (mid := [np, nf]) layout setup arities checked ok imports points members
    (.inr rfl) sent early

end VLean.K.History.Batch
