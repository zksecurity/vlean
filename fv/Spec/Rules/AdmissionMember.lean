/-
The member publication shared by direct, family and nested admission.
Rust rule/inductive.rs Rule::publish_inductive_member and interface.rs bound_root,
inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Store and Inputs supply the same records, independent typing judgments and trace
observations as AdmissionTrace. The coordinate, admission and type carry the row rank. Address and
core carry no rank. Visibility gates the coordinate and the interface lookup.
The private branch ignores the bound digest, so its witness can always be
chosen as the tagged hash even when the circuit disables that hash lookup. Store.Valid is a separate trace hypothesis.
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
  block : Digest
  interfaces : Digest
  bound : Digest
  info : Digest
  address : Digest
  core : Digest

-- rule/inductive.rs Rule::publish_inductive_member
structure MemberPublication.Checks (m : MemberPublication) (s : Store) (j : Inputs s) : Prop where
  rank : (s.slot m.slot).rank = m.rank
  noValue : (s.slot m.slot).hasValue = 0
  slotAxioms : s.stored .axiomSet (s.slot m.slot).axioms
  expectedAxioms : s.stored .axiomSet m.axioms
  sameAxioms : (s.axiomSet (s.slot m.slot).axioms).digest = (s.axiomSet m.axioms).digest
  privacy : j.read (.slotPrivate m.slot m.isPrivate)
  interfaceRoot : m.isPrivate = 0 → j.read (.interfaceRoot m.rank m.interfaces)
  bound : m.bound = s.tagged .blockInterface [] [m.block, m.interfaces]
  address : m.address = s.tagged .addrMember [m.role, m.memberIndex, m.ctorIndex]
    [if m.isPrivate = 1 then m.block else m.bound]
  slotAddress : m.address = (s.slot m.slot).address
  core : m.core = s.tagged .core [] [m.address, m.info, (s.axiomSet (s.slot m.slot).axioms).digest]

-- rule/inductive.rs Rule::publish_inductive_member
def MemberPublication.outputs (m : MemberPublication) (s : Store) : List Publication := [
  ⟨1 - m.isPrivate, .free, .interfaceCoordinate m.rank m.slot m.role m.memberIndex m.ctorIndex⟩,
  ⟨1, .free, .address m.slot m.address⟩,
  ⟨1, .free, .exportCore m.slot m.core⟩,
  ⟨1, .free, .admitted m.slot m.rank⟩,
  ⟨1, .free, .constType m.slot (s.slot m.slot).u (s.slot m.slot).ty m.rank⟩]

end VLean.AdmissionRules
