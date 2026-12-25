import Proof.K.Nested.Formation.SourceGroup.Row
import Proof.J0.Functional

/-! The source group behind a bound root.

A block type row ties a bound root to one slot of the batch: it opens the
bound root as the hash of a structural root and an interface root, and the
address of the slot as the address of the former at position `i` under it.
This file turns that into the group and the member that
`View.SourceGroupReads` asks for.

What is assumed of a family (`Rooted`) is logged evidence only: its
structural root hashes the header of its dimensions and one digest for each
member, and the address of each former is the member address at its position
under the bound root of this structural root and one interface root. What is
assumed of the batch (`Homed`) is that an inductive slot whose address a block
type row opens is a former of some such family. Neither says which family a
root denotes or where the slot stands in it.

The slot is the former of a family, so its address is logged twice: by the row
under the requested roots at `i`, and by the family under its own roots at its
own position. Slot numbers are injective on addresses and the log has no
collisions, so the roots and the two positions are the same.

`groupAt` chooses a family for each bound root. A bound root opens to one
structural root and one interface root (`bound_eq`). Two families with both
roots in common have the same dimensions, since the structural root opens in
one way, and the same former slots, since their member addresses are the same
hashes (`Rooted.former_eq`). Two families may share a structural root under
different interface roots. They then have different bound roots, and nothing is
assumed about them. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup
open Swirl J0 Expressions Core Core.Families Core.Families.Nested

variable {log : Log} {slot : Digest → Nat}

theorem absorb_unique (functional : Functional log) {state a b : Digest} {blocks : List Digest}
    (left : Absorb log state blocks a) (right : Absorb log state blocks b) : a = b := by
  induction left generalizing b with
  | done => cases right; rfl
  | step one _ ih =>
    cases right with
    | step two tail =>
      cases functional _ one _ two rfl rfl
      exact ih tail

/-- A bound root opens to one structural root and one interface root. -/
theorem bound_eq (good : ¬Bad log) {root root' x x' bound : Digest}
    (h : Hash log 58 [root, x] bound) (h' : Hash log 58 [root', x'] bound) :
    root = root' ∧ x = x' := by
  unfold Hash at h h'
  have eq := (blocks_of_absorb good h).symm.trans (blocks_of_absorb good h')
  simp only [List.cons.injEq, and_true, true_and] at eq
  exact eq

/-- An address opens to one structural root, one interface root and one position. -/
theorem MemberAddress.eq (good : ¬Bad log) {root root' x x' : Digest} {i i' : F} {a : Digest}
    (h : MemberAddress log root x i a) (h' : MemberAddress log root' x' i' a) :
    root = root' ∧ x = x' ∧ i = i' := by
  obtain ⟨bound, hashed, opened⟩ := h
  obtain ⟨bound', hashed', opened'⟩ := h'
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good opened')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨roots, interfaces⟩ := bound_eq good hashed hashed'
  exact ⟨roots, interfaces, rfl⟩

/-- The roots and the position determine the address. -/
theorem MemberAddress.unique (functional : Functional log) {root x : Digest} {i : F}
    {a a' : Digest} (h : MemberAddress log root x i a) (h' : MemberAddress log root x i a') :
    a = a' := by
  obtain ⟨bound, hashed, opened⟩ := h
  obtain ⟨bound', hashed', opened'⟩ := h'
  cases absorb_unique functional hashed hashed'
  exact absorb_unique functional opened opened'

/-- Logged evidence for a family with structural root `root` and interface
root `interfaces`. The root hashes the header of the family's dimensions and
one digest for each member. The slot of each former has the member address of
its position. -/
structure Rooted (log : Log) (slot : Digest → Nat) (g : SourceGroup) (root interfaces : Digest) :
    Prop where
  header : ∃ (u np count : F) (specs : List Digest), u.val = g.numUniverses ∧
    np.val = g.numParams ∧ specs.length = g.members.length ∧
    Absorb log zero (blockHeader u np count :: specs) root
  members : ∀ {j : Nat} {m : SourceMember}, g.members[j]? = some m →
    ∃ (i : F) (address : Digest), i.val = j ∧ MemberAddress log root interfaces i address ∧
      m.former.index = slot address

/-- A family has the dimensions of any opening of its structural root. -/
theorem Rooted.dims (good : ¬Bad log) {g : SourceGroup} {root x : Digest} {u np count : F}
    {specs : List Digest} (h : Rooted log slot g root x)
    (opened : Absorb log zero (blockHeader u np count :: specs) root) :
    g.numUniverses = u.val ∧ g.numParams = np.val ∧ g.members.length = specs.length := by
  obtain ⟨u', np', count', specs', hu, hn, len, chain⟩ := h.header
  obtain ⟨rfl, rfl, rfl, rfl⟩ := header_eq good chain opened
  exact ⟨hu.symm, hn.symm, len.symm⟩

/-- Two families with one structural root and one interface root have the same
slot for the former at each position. -/
theorem Rooted.former_eq (good : ¬Bad log) (functional : Functional log) {g g' : SourceGroup}
    {root x : Digest} (h : Rooted log slot g root x) (h' : Rooted log slot g' root x)
    {j : Nat} {m : SourceMember} (at_ : g.members[j]? = some m) :
    ∃ m', g'.members[j]? = some m' ∧ m'.former.index = m.former.index := by
  obtain ⟨_, _, _, specs, _, _, len, chain⟩ := h.header
  have size := (h'.dims good chain).2.2
  have inside : j < g'.members.length := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  obtain ⟨i, a, ival, address, index⟩ := h.members at_
  obtain ⟨i', a', ival', address', index'⟩ := h'.members (List.getElem?_eq_getElem inside)
  cases Fin.ext (ival.trans ival'.symm)
  cases address.unique functional address'
  exact ⟨_, List.getElem?_eq_getElem inside, index'.trans index.symm⟩

/-- A family with a member has one structural root and one interface root. -/
theorem Rooted.root_eq (good : ¬Bad log) (injective : Function.Injective slot) {g : SourceGroup}
    {root root' x x' : Digest} (h : Rooted log slot g root x) (h' : Rooted log slot g root' x')
    (nonempty : g.members ≠ []) : root = root' ∧ x = x' := by
  obtain ⟨m, rest, shape⟩ := List.exists_cons_of_ne_nil nonempty
  have at_ : g.members[0]? = some m := by rw [shape]; rfl
  obtain ⟨i, a, _, address, index⟩ := h.members at_
  obtain ⟨i', a', _, address', index'⟩ := h'.members at_
  cases injective (index.symm.trans index')
  exact ⟨(address.eq good address').1, (address.eq good address').2.1⟩

/-- Every family that a batch may refer to has logged evidence. -/
def Families (log : Log) (slot : Digest → Nat) (Group : SourceGroup → Prop) : Prop :=
  ∀ {g}, Group g → ∃ root interfaces, Rooted log slot g root interfaces

/-- An inductive slot whose address opens as the address of a former is a
former of one of the families. -/
def Homed (log : Log) (events : List Event) (d : Decoders) (Group : SourceGroup → Prop) : Prop :=
  ∀ {id u : F} {tail : List F} {address : Digest},
    ((7, id :: 4 :: u :: tail), (1 : F)) ∈ events → ((28, id :: address), (1 : F)) ∈ events →
    (∃ root interfaces i, MemberAddress log root interfaces i address) →
    ∃ g, Group g ∧ ∃ m ∈ g.members, m.former.index = d.slot id

/-- A member of the group at a root that belongs to no family. -/
def filler : SourceMember := ⟨⟨0, .anonymous, .bvar 0⟩, 0, []⟩

open Classical in
/-- The group of a bound root: a family with the two roots that it hashes if
there is one. A structural root of no family can also have a completed prefix.
It still opens to a header and some digests, and the group of a bound root
over it has these dimensions. -/
noncomputable def groupAt (log : Log) (slot : Digest → Nat) (Group : SourceGroup → Prop)
    (bound : Digest) : SourceGroup :=
  if known : ∃ g, Group g ∧ ∃ root x, Rooted log slot g root x ∧
      Hash log 58 [root, x] bound then known.choose
  else if opened : ∃ h : F × F × F × List Digest, ∃ root x,
      Absorb log zero (blockHeader h.1 h.2.1 h.2.2.1 :: h.2.2.2) root ∧
        Hash log 58 [root, x] bound then
    ⟨opened.choose.2.1.val, opened.choose.1.val, List.replicate opened.choose.2.2.2.length filler,
      false⟩
  else ⟨0, 0, [], false⟩

variable {Group : SourceGroup → Prop}

/-- The group of a bound root has the dimensions of any opening of its
structural root. -/
theorem groupAt_dims (good : ¬Bad log) {root x bound : Digest} {u np count : F}
    {specs : List Digest} (opened : Absorb log zero (blockHeader u np count :: specs) root)
    (hashed : Hash log 58 [root, x] bound) :
    (groupAt log slot Group bound).numUniverses = u.val ∧
      (groupAt log slot Group bound).numParams = np.val ∧
      (groupAt log slot Group bound).members.length = specs.length := by
  unfold groupAt
  split
  · next known =>
    obtain ⟨_, _, _, rooted, hashed'⟩ := known.choose_spec
    obtain ⟨same, _⟩ := bound_eq good hashed' hashed
    exact (same ▸ rooted).dims good opened
  · have found : ∃ h : F × F × F × List Digest, ∃ root x,
        Absorb log zero (blockHeader h.1 h.2.1 h.2.2.1 :: h.2.2.2) root ∧
          Hash log 58 [root, x] bound := ⟨(u, np, count, specs), root, x, opened, hashed⟩
    rw [dite_eq_left found]
    obtain ⟨_, _, opened', hashed'⟩ := found.choose_spec
    obtain ⟨same, _⟩ := bound_eq good hashed' hashed
    obtain ⟨hu, hn, _, hs⟩ := header_eq good (same ▸ opened') opened
    simp only [List.length_replicate]
    exact ⟨congrArg Fin.val hu, congrArg Fin.val hn, congrArg List.length hs⟩

variable {events : List Event} {d : Decoders}

/-- When a row reads the completed prefix of a structural root together with a
member address under a bound root over it, the group of this bound root is a
family, and the slot of the address is its former at the position of the
address. -/
theorem groupAt_member (good : ¬Bad log) (functional : Functional log)
    (injective : Function.Injective slot) (families : Families log slot Group)
    (homed : Homed log events d Group)
    (addresses : ∀ {id : F} {address : Digest},
      ((28, id :: address), (1 : F)) ∈ events → d.slot id = slot address)
    {root interfaces bound address : Digest} {u np count i id : F} {specs : List Digest}
    (hashed : Hash log 58 [root, interfaces] bound)
    (opened : Absorb log zero (blockHeader u np count :: specs) root)
    (member : MemberAddress log root interfaces i address)
    (request : ((28, id :: address), (1 : F)) ∈ events)
    (record : ∃ tail, ((7, id :: 4 :: u :: tail), (1 : F)) ∈ events) :
    Group (groupAt log slot Group bound) ∧
      ∃ m, (groupAt log slot Group bound).members[i.val]? = some m ∧
        m.former.index = d.slot id := by
  obtain ⟨tail, record⟩ := record
  obtain ⟨g, inGroup, m, mem, index⟩ := homed record request ⟨root, interfaces, i, member⟩
  obtain ⟨root', x', rooted⟩ := families inGroup
  obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
  obtain ⟨i', address', ival, member', index'⟩ := rooted.members at_
  have same : address' = address := injective (index'.symm.trans (index.trans (addresses request)))
  subst same
  obtain ⟨rfl, rfl, rfl⟩ := member'.eq good member
  subst ival
  have known : ∃ g, Group g ∧ ∃ root x, Rooted log slot g root x ∧
      Hash log 58 [root, x] bound := ⟨g, inGroup, _, _, rooted, hashed⟩
  rw [groupAt, dite_eq_left known]
  obtain ⟨inGroup', r, x, rooted', hashed'⟩ := known.choose_spec
  obtain ⟨roots, interfaces⟩ := bound_eq good hashed' hashed
  obtain ⟨m', at', index''⟩ :=
    rooted.former_eq good functional (roots ▸ interfaces ▸ rooted') at_
  exact ⟨inGroup', m', at', index''.trans index⟩

end VLean.K.Nested.Formation.SourceGroup
