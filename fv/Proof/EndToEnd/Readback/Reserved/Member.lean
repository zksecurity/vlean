import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Families
import Proof.K.History.Installation
import Proof.K.History.Reuse.Block

/-! The type of a stored member of a reserved family.

The address of the member opens to one interface, and this interface has one
digest of the type. The evidence of the record and the batch read this digest
as terms. In both, a local reference names the only former of the block, and
any other reference is the address that it names. So the two terms are equal,
and the stored type has the name term of the record. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl J0 K Core.Admission K.Expressions
open K.History (Assignment Batch Layout)
open K.Family
open K.Slot.CtorPositions (absorb_functional)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {former addr bound : J0.Digest} {q id : F}

/-- A reference at the rank of a member of the block means the same slot in the
batch and in the evidence of the record. -/
theorem Ref.refers (b : Batch key params log) (layout : Layout key) (setup : K.History.Setup params log)
    (checks : Batch.PackageChecks key) {at_ : K.Slot.FamilyIds.Coords}
    (parent : Absorb log J0.zero [address![54,0,0,0], bound] former)
    (own : Relative.Bound b.w.traces b.events log q id at_ bound) {ref : J0.Digest} {n n' : Nat}
    (left : Relative.Refers ids.slot b.w.traces b.events log q ref n)
    (right : Ref log ids former ref n') : n = n' := by
  obtain ⟨_, replay⟩ := setup.replay
  have relative := checks.common.relative
  obtain ⟨slot, reference, rfl⟩ := left
  rcases K.Family.Relative.reference_cases b.evaluated relative.rules relative.members relative.sealed
      layout.privacy replay b.logged reference
    with ⟨at', bound', other, hash⟩ | ⟨rfl, _, _, record⟩
  · rcases right with ⟨localRef, rfl⟩ | ⟨foreign, _⟩
    · obtain rfl := K.Family.Common.common_self b layout setup checks.common q ⟨_, _, own⟩ ⟨_, _, other⟩
      obtain ⟨role, i, j⟩ := K.Family.RuleFields.local_reference_unique setup.good hash localRef
      have address := other.address
      rw [role, i, j] at address
      rw [absorb_functional setup.functional address parent]
    · exact (foreign (by rw [blocks_of_absorb setup.good hash]; rfl)).elim
  · rcases right with ⟨localRef, _⟩ | ⟨_, rfl⟩
    · exact (K.Family.Relative.address_not_local b layout setup record localRef).elim
    · rfl

/-- The stored type of a member is the type of its pinned record. -/
theorem MemberSpec.matches {ps : List ConLeche.Name} {record : ConLeche.Name × ConLeche.Expr}
    {header : J0.Digest} {role i j : F} {u : Nat} {ty : VLean.Expr}
    (member : MemberSpec log ids former addr ps record header)
    (parent : Absorb log J0.zero [address![54,0,0,0], bound] former)
    (own : Absorb log J0.zero [address![54,role,i,j], bound] addr)
    (b : Batch key params log) (layout : Layout key) (setup : K.History.Setup params log)
    (checks : Batch.PackageChecks key)
    (stored : K.History.Reuse.Stored b ids (ids.slot addr) u ty) :
    Reserved.namedTerm (fun i => some (ids.name i)) ps ty = record.2 := by
  obtain ⟨id, _, _, type, _, _, _, _, _, kind, declared, sent, slot, _, rfl⟩ := stored
  have address : Address.read b.w.traces id = addr := ids.distinct slot
  obtain ⟨info, name, d, e, exposed, opens, reads, eq⟩ := member.reading
  obtain ⟨rank, _, bound', info', at_, exposed', _, _, d', _, opens', asked⟩ :=
    K.Family.MemberType.type_of_slot b layout setup checks.common.relative checks.memberTypes sent kind declared
  rw [address] at exposed'
  obtain rfl := exposed.eq setup.good exposed'
  have same := (blocks_of_absorb setup.good opens').symm.trans (blocks_of_absorb setup.good opens)
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, rfl, _⟩ := same
  have root := at_.address
  rw [address] at root
  have same := (blocks_of_absorb setup.good root).symm.trans (blocks_of_absorb setup.good own)
  simp only [List.cons.injEq, and_true, true_and] at same
  obtain ⟨_, rfl⟩ := same
  rw [(K.Family.Relative.term_reads b layout setup checks.terms ids asked).unique setup.good reads
    (Ref.refers b layout setup checks parent at_)]
  exact eq

end VLean.EndToEnd.ReservedNames

#print axioms VLean.EndToEnd.ReservedNames.Ref.refers
#print axioms VLean.EndToEnd.ReservedNames.MemberSpec.matches
