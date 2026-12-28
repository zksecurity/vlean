import Proof.K.Family.MemberType.Local
import Proof.K.Slot.FamilyIds.Arity

/-! Two declarations of one member have the same universe count and the same type.

The address of a member opens to one interface. This interface has the digest of the
type relative to the block, and `Family/Common.lean` proves that such a digest
determines the term when both ranks publish a member with one address.

- `type_unique`: two slots with one address that their batches declare have the same
  type. It does not need the checks of imported members.
- `member_unique`: they also have the same universe count.
- `History.Batch.member_type`: the same for two batches of one key.

A slot is declared by its batch if its record has a nonzero rank. The theorems do not
cover an import, because an import may leave its local type unopened. No theorem here
has a hypothesis on the meaning of a batch. -/

set_option autoImplicit false
namespace VLean.K.Family.MemberType
open Swirl J0 Expressions ExportCore

variable {key key' : OracleCircuit} {params params' : Array F} {log : Log}
  {id id' kind kind' u u' ty ty' v v' hasValue hasValue' ax ax' q q' : F} {tail tail' : List F}

/-- Two declared members with one address have the same type. -/
theorem type_unique (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (common : Common.Checks key) (common' : Common.Checks key')
    (types : checkInventory key = true) (types' : checkInventory key' = true) (ids : History.Assignment)
    (sent : ((7, id :: kind :: u :: ty :: v :: hasValue :: ax :: q :: tail), (1 : F)) ∈ b.events)
    (sent' : ((7, id' :: kind' :: u' :: ty' :: v' :: hasValue' :: ax' :: q' :: tail'), (1 : F)) ∈ b'.events)
    (member : kind ∈ ([4, 5, 6] : List F)) (member' : kind' ∈ ([4, 5, 6] : List F))
    (own : q ≠ 0) (own' : q' ≠ 0) (address : Address.read b.w.traces id = Address.read b'.w.traces id') :
    readExpr (b.localReader ids) b.w.traces ty = readExpr (b'.localReader ids) b'.w.traces ty' := by
  obtain ⟨_, _, _, _, bound, exposed, _, _, _, _, opens, asked⟩ :=
    type_of_slot b layout setup common.relative types sent member own
  obtain ⟨_, _, _, _, bound', exposed', _, _, _, _, opens', asked'⟩ :=
    type_of_slot b' layout' setup' common'.relative types' sent' member' own'
  rw [← address] at exposed'
  cases exposed.eq setup.good exposed'
  have same := (blocks_of_absorb setup.good opens).symm.trans (blocks_of_absorb setup.good opens')
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, rfl, _⟩ := same
  exact Common.term_unique b b' layout layout' setup setup' common common' bound bound' address ids asked asked'

/-- Two declared members with one address have the same universe count and the same
type. The batches may have different keys. -/
theorem member_unique (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (common : Common.Checks key) (common' : Common.Checks key')
    (interfaces : Slot.FamilyIds.Checks key) (interfaces' : Slot.FamilyIds.Checks key')
    (arities : Slot.checkImportArities key = true) (arities' : Slot.checkImportArities key' = true)
    (types : checkInventory key = true) (types' : checkInventory key' = true) (ids : History.Assignment)
    (sent : ((7, id :: kind :: u :: ty :: v :: hasValue :: ax :: q :: tail), (1 : F)) ∈ b.events)
    (sent' : ((7, id' :: kind' :: u' :: ty' :: v' :: hasValue' :: ax' :: q' :: tail'), (1 : F)) ∈ b'.events)
    (member : kind ∈ ([4, 5, 6] : List F)) (member' : kind' ∈ ([4, 5, 6] : List F))
    (own : q ≠ 0) (own' : q' ≠ 0) (address : Address.read b.w.traces id = Address.read b'.w.traces id') :
    u = u' ∧ readExpr (b.localReader ids) b.w.traces ty = readExpr (b'.localReader ids) b'.w.traces ty' :=
  ⟨b.member_arity b' layout layout' setup setup' interfaces interfaces' arities arities' sent sent'
      member member' address,
    type_unique b b' layout layout' setup setup' common common' types types' ids sent sent'
      member member' own own' address⟩

end VLean.K.Family.MemberType

namespace VLean.K.History.Batch
open Swirl J0 Expressions

/-- Two slots for inductive types, constructors or recursors that two batches declare
at one address have the same universe count and the same type. -/
theorem member_type {key : OracleCircuit} {params : Array F} {log : Log} (b b' : Batch key params log)
    (layout : Layout key) (setup : Setup params log) (common : Family.Common.Checks key)
    (interfaces : Slot.FamilyIds.Checks key) (arities : Slot.checkImportArities key = true)
    (types : Family.MemberType.checkInventory key = true) (ids : Assignment)
    {id id' kind kind' u u' ty ty' v v' hasValue hasValue' ax ax' q q' : F} {tail tail' : List F}
    (sent : ((7, id :: kind :: u :: ty :: v :: hasValue :: ax :: q :: tail), (1 : F)) ∈ b.events)
    (sent' : ((7, id' :: kind' :: u' :: ty' :: v' :: hasValue' :: ax' :: q' :: tail'), (1 : F)) ∈ b'.events)
    (member : kind ∈ ([4, 5, 6] : List F)) (member' : kind' ∈ ([4, 5, 6] : List F))
    (own : q ≠ 0) (own' : q' ≠ 0) (address : Address.read b.w.traces id = Address.read b'.w.traces id') :
    u = u' ∧ readExpr (b.localReader ids) b.w.traces ty = readExpr (b'.localReader ids) b'.w.traces ty' :=
  Family.MemberType.member_unique b b' layout layout setup setup common common interfaces interfaces
    arities arities types types ids sent sent' member member' own own' address

end VLean.K.History.Batch

#print axioms VLean.K.Family.MemberType.type_of_slot
#print axioms VLean.K.Family.MemberType.type_unique
#print axioms VLean.K.Family.MemberType.member_unique
#print axioms VLean.K.History.Batch.member_type
