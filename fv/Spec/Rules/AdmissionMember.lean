/-
Checks and outputs shared by direct, family and nested member publication.
See rule/inductive.rs Rule::publish_inductive_member and interface.rs bound_root.
The interface coordinate, admission and type facts carry the row rank. The
address and export core carry no rank. Only a public member reads the interface
root and publishes a coordinate. A private member can take the tagged hash as
its bound witness because the address calculation ignores that witness.

No theorem covers this file. Store.Valid (in AdmissionStore.lean) states the store
invariants a future admission theorem would assume. Nothing uses it yet.
Link to Rust: mirror by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c; no CI check of the correspondence.
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false

namespace VLean.AdmissionRules

structure MemberPublication where
  slot : Cell
  rank : Cell
  role : Cell
  memberIndex : Cell
  ctorIndex : Cell
  axioms : Cell
  isPrivate : Cell
  block : Value
  interfaces : Value
  bound : Value
  info : Value
  address : Value
  core : Value

-- rule/inductive.rs Rule::publish_inductive_member
structure MemberPublication.Checks (m : MemberPublication) (s : Store) (j : Inputs s) : Prop where
  rank : (s.slot m.slot).rank = m.rank
  noValue : (s.slot m.slot).hasValue = 0
  slotAxioms : s.stored .axiomSet (s.slot m.slot).axioms
  expectedAxioms : s.stored .axiomSet m.axioms
  sameAxioms : (s.axiomSet (s.slot m.slot).axioms).members = (s.axiomSet m.axioms).members
  privacy : j.read (.slotPrivate m.slot m.isPrivate)
  interfaceRoot : m.isPrivate = 0 → j.read (.interfaceRoot m.rank m.interfaces)
  bound : m.bound = Value.record .blockInterface [] [m.block, m.interfaces]
  address : m.address = Value.record .addrMember [m.role, m.memberIndex, m.ctorIndex]
    [if m.isPrivate = 1 then m.block else m.bound]
  slotAddress : m.address = (s.slot m.slot).address
  core : m.core = Value.record .core [] [m.address, m.info, Value.axioms (s.axiomSet (s.slot m.slot).axioms).members]

-- rule/inductive.rs Rule::publish_inductive_member
def MemberPublication.outputs (m : MemberPublication) (s : Store) : List Publication := [
  ⟨1 - m.isPrivate, .free, .interfaceCoordinate m.rank m.slot m.role m.memberIndex m.ctorIndex⟩,
  ⟨1, .free, .address m.slot m.address⟩,
  ⟨1, .free, .exportCore m.slot m.core⟩,
  ⟨1, .free, .admitted m.slot m.rank⟩,
  ⟨1, .free, .constType m.slot (s.slot m.slot).u (s.slot m.slot).ty m.rank⟩]

end VLean.AdmissionRules
