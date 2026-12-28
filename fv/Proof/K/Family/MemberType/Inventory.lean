import Proof.K.Slot.FamilyIds.Inventory

/-! The type that an interface row absorbs.

`member` in `crates/vlean-circuit/src/interface.rs` builds AIRs 73 to 75. Each row
reads the record of its slot, and `relative_term` requests the digest of the type
in this record on bus 136, at the rank of the row. `Slot/FamilyIds/Inventory.lean`
lists the record and the compression of the digest, but not this request. This
file adds it. -/

set_option autoImplicit false
namespace VLean.K.Family.MemberType
open Swirl
open LevelNorm (Member need)
open Nested.Header (contains)
open Nested.Publication (digest)
open Slot.FamilyIds (Kind kinds)

local notation "c" => Swirl.Expr.cur

/-- The request for the digest of the type. The rank is in column 1. The record of
the slot starts in column 2, so its type is in column 5. The row absorbs the
digest at `x.type` after the name. -/
def typeRead (x : Kind) : Interaction := need 0 136 ([c 1, c 5] ++ digest x.type)

/-- The interface row with this request only. -/
def reader (x : Kind) : Member := Slot.FamilyIds.rule x.air 0 [] [typeRead x] []

/-- AIRs 73 to 75 request the digests of their types. -/
def checkInventory (key : OracleCircuit) : Bool :=
  kinds.all fun x => (key.circuit.airs[x.air]?).any (contains (reader x))

end VLean.K.Family.MemberType
