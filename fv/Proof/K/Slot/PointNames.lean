import Proof.K.Slot.PointNames.Import
import Proof.K.Slot.PublicNames

/-! In a checked batch, the name in a point Slot read is the name
committed by its address. Public-name ordering then makes that address
identify at most one local slot. -/

set_option autoImplicit false
namespace VLean.K.Slot.PointNames

open Swirl J0 Expressions ExportCore

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {id other : F} {fields otherFields : List F} {log : Log}

theorem point_name (batch : Batch key params pvs heights traces events)
    (layout : History.Layout key) (setup : History.Setup params log)
    (checked : checkImports key = true)
    (declarations : Judgment.Constants.checkDeclarationRanks key = true)
    (gets : Arrays.checkGet key = true)
    (compress : UnitCompressLogged log events)
    (imports : ImportsBacked log (Produced key params log) events)
    (read : ((7, id :: fields), (1 : F)) ∈ events)
    (point : fields.headD 0 ∈ ([0, 1, 2, 3] : List F)) :
    (fields.drop 7).take 8 = (blocks log (Address.read traces id)).getD 1 [] := by
  cases fields with
  | nil =>
    obtain ⟨_, balance, ext⟩ := batch.balance
    obtain ⟨s, _, _, bus, found⟩ := Stores.lookup_of_evaluate batch.decoded batch.stores
      batch.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) read
    have eq : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
    subst s
    have empty := found.fieldsEq
    change ([] : List F) = _ :: _ at empty
    contradiction
  | cons kind tail =>
    obtain ⟨_, replay⟩ := setup.replay
    obtain ⟨_, _, owner⟩ := Kind.owner batch layout.judgments.declarations.owner read
    obtain ⟨_, _, _, _, address, _, source⟩ := owner.source batch
      layout.judgments.declarations.sources replay compress setup.good imports
    rw [address]
    rcases source with ⟨_, src, producer⟩ | ⟨_, src⟩
    · exact imported_name batch layout gets checked replay compress
        setup.good setup.functional src producer read point
    · exact local_name batch layout declarations compress setup.good src read point

/-- Two point reads at the same address in the batch have equal local slot IDs. -/
theorem point_address_same_id (batch : Batch key params pvs heights traces events)
    (layout : History.Layout key) (setup : History.Setup params log)
    (checked : checkImports key = true)
    (declarations : Judgment.Constants.checkDeclarationRanks key = true)
    (gets : Arrays.checkGet key = true)
    (names : PublicNames.checkInventory key = true)
    (compress : UnitCompressLogged log events)
    (imports : ImportsBacked log (Produced key params log) events)
    (left : ((7, id :: fields), (1 : F)) ∈ events)
    (right : ((7, other :: otherFields), (1 : F)) ∈ events)
    (leftKind : fields.headD 0 ∈ ([0, 1, 2, 3] : List F))
    (rightKind : otherFields.headD 0 ∈ ([0, 1, 2, 3] : List F))
    (same : Address.read traces id = Address.read traces other) :
    id = other := by
  apply PublicNames.point_requests_same_id batch names left right leftKind rightKind
  rw [point_name batch layout setup checked declarations gets compress imports left leftKind,
    point_name batch layout setup checked declarations gets compress imports right rightKind, same]

end VLean.K.Slot.PointNames

#print axioms VLean.K.Slot.PointNames.point_name
#print axioms VLean.K.Slot.PointNames.point_address_same_id
