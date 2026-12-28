import Proof.K.History.Evidence
import Proof.K.Family.DataFields
import Proof.K.Family.RecData.Headers

/-! Interface records for the declarations in a history. The data are
indexed by address so that a later batch may use a different local slot. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Core.Admission Core.Families
open Core.Families.Nested (PublicBlock)
open Family.DataFields (Describes)
open Family.RecData (RecHeader)

/-- The fields in the interface header, with their natural values. -/
def IndAt (ids : Assignment) (log : Log) (i p n c flag : Nat) : Prop :=
  ∃ np ni nc rf : F, Describes log (ids.address i) 84 [np, ni, nc, rf] ∧
    np.val = p ∧ ni.val = n ∧ nc.val = c ∧ rf.val = flag

def CtorAt (ids : Assignment) (log : Log) (i p n : Nat) : Prop :=
  ∃ np nf : F, Describes log (ids.address i) 85 [np, nf] ∧ np.val = p ∧ nf.val = n

def RecAt (ids : Assignment) (log : Log) (i p pre n : Nat) (k : Bool) : Prop :=
  ∃ info, Slot.FamilyIds.Exposes log (ids.address i) info ∧
    ∃ np ni motives minors isK : F, RecHeader log info np ni motives minors isK ∧
      np.val = p ∧ np.val + motives.val + minors.val = pre ∧ ni.val = n ∧ isK.val = k.toNat

structure MemberFields (ids : Assignment) (log : Log) (B : Core.Families.Block) : Prop where
  former : ∀ m ∈ B.members,
    IndAt ids log m.former.index B.numParams m.numIndices m.ctors.length B.recursive.toNat
  ctor : ∀ m ∈ B.members, ∀ k ∈ m.ctors,
    CtorAt ids log k.index B.numParams k.numFields

structure FamilyFields (ids : Assignment) (log : Log) (B : Core.Families.Block) : Prop
    extends MemberFields ids log B where
  recursor : ∀ m ∈ B.members, RecAt ids log m.recursor.index B.numParams B.recPrefix m.numIndices m.isK

structure NestedFields (ids : Assignment) (log : Log) (p : PublicBlock) : Prop
    extends MemberFields ids log p.original where
  recursor : ∀ r ∈ p.recursors,
    RecAt ids log r.constant.index p.original.numParams p.recPrefix r.numIndices false

structure Fields (ids : Assignment) (log : Log) (ds : List Declaration) : Prop where
  ordinary : ∀ {B}, Declaration.family B ∈ ds → FamilyFields ids log B
  nested : ∀ {p}, Declaration.nested p ∈ ds → NestedFields ids log p

end VLean.K.History
