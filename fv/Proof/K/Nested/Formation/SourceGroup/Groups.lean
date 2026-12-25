import Proof.K.Nested.Formation.SourceGroup.Row
import Proof.J0.Functional

/-! The source group behind a structural root.

A block type row ties a structural root to one slot of the batch: it opens the
address of the slot as the address of the former at position `i` under a bound
root over the structural root. This file turns that into the group and the
member that `View.SourceGroupReads` asks for.

What is assumed of a family (`Rooted`) is logged evidence only: its
structural root hashes the header of its dimensions and one digest for each
member, and the address of each former is the member address at its position
under the bound root of this structural root and one interface root. What is
assumed of the batch (`Homed`) is that an inductive slot whose address a block
type row opens is a former of some such family. Neither says which family a
structural root denotes or where the slot stands in it.

The slot is the former of a family, so its address is logged twice: by the row
under the requested root at `i`, and by the family under its own root at its
own position. Slot numbers are injective on addresses and the log has no
collisions, so the two roots and the two positions are the same.

`groupAt` chooses a family for each structural root. Two families with one
structural root have the same dimensions, since the root opens in one way.
Their formers are the same slots when they also have one interface root, since
then their member addresses are the same hashes. `Families.single` asks for
exactly this: among the families, a structural root is bound to one interface
root. The evidence of a single family cannot give it. `Rooted.former_eq` is
the step that uses it. -/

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

/-- An address opens to one structural root, one interface root and one position. -/
theorem MemberAddress.eq (good : ¬Bad log) {root root' x x' : Digest} {i i' : F} {a : Digest}
    (h : MemberAddress log root x i a) (h' : MemberAddress log root' x' i' a) :
    root = root' ∧ x = x' ∧ i = i' := by
  obtain ⟨bound, hashed, opened⟩ := h
  obtain ⟨bound', hashed', opened'⟩ := h'
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good opened')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  unfold Hash at hashed hashed'
  have eq := (blocks_of_absorb good hashed).symm.trans (blocks_of_absorb good hashed')
  simp only [List.cons.injEq, and_true, true_and] at eq
  exact ⟨eq.1, eq.2, rfl⟩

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

/-- The families that a batch may refer to. Each has logged evidence, and no
structural root is bound to two interface roots. -/
structure Families (log : Log) (slot : Digest → Nat) (Group : SourceGroup → Prop) : Prop where
  rooted : ∀ {g}, Group g → ∃ root interfaces, Rooted log slot g root interfaces
  single : ∀ {g g' : SourceGroup} {root x x' : Digest}, Group g → Group g' →
    Rooted log slot g root x → Rooted log slot g' root x' → g.members ≠ [] → x = x'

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
/-- The group of a structural root: a family with this root if there is one.
A request for a completed prefix can also come from a row of the prefix chain
itself, at a root of no family. Such a root still opens to a header and some
digests, and its group has these dimensions. -/
noncomputable def groupAt (log : Log) (slot : Digest → Nat) (Group : SourceGroup → Prop)
    (root : Digest) : SourceGroup :=
  if known : ∃ g, Group g ∧ ∃ x, Rooted log slot g root x then known.choose
  else if opened : ∃ h : F × F × F × List Digest,
      Absorb log zero (blockHeader h.1 h.2.1 h.2.2.1 :: h.2.2.2) root then
    ⟨opened.choose.2.1.val, opened.choose.1.val, List.replicate opened.choose.2.2.2.length filler,
      false⟩
  else ⟨0, 0, [], false⟩

variable {Group : SourceGroup → Prop}

/-- The group of a root has the dimensions of any opening of the root. -/
theorem groupAt_dims (good : ¬Bad log) {root : Digest} {u np count : F} {specs : List Digest}
    (opened : Absorb log zero (blockHeader u np count :: specs) root) :
    (groupAt log slot Group root).numUniverses = u.val ∧
      (groupAt log slot Group root).numParams = np.val ∧
      (groupAt log slot Group root).members.length = specs.length := by
  unfold groupAt
  split
  · next known =>
    obtain ⟨_, _, rooted⟩ := known.choose_spec
    exact rooted.dims good opened
  · have found : ∃ h : F × F × F × List Digest,
        Absorb log zero (blockHeader h.1 h.2.1 h.2.2.1 :: h.2.2.2) root := ⟨(u, np, count, specs), opened⟩
    rw [dite_eq_left found]
    obtain ⟨hu, hn, _, hs⟩ := header_eq good found.choose_spec opened
    simp only [List.length_replicate]
    exact ⟨congrArg Fin.val hu, congrArg Fin.val hn, congrArg List.length hs⟩

variable {events : List Event} {d : Decoders}

/-- The group of a root whose completed prefix a row reads together with a
member address is a family, and the slot of this address is its former at the
position of the address. -/
theorem groupAt_member (good : ¬Bad log) (functional : Functional log)
    (injective : Function.Injective slot) (families : Families log slot Group)
    (homed : Homed log events d Group)
    (addresses : ∀ {id : F} {address : Digest},
      ((28, id :: address), (1 : F)) ∈ events → d.slot id = slot address)
    {root interfaces address : Digest} {u np count i id : F} {specs : List Digest}
    (opened : Absorb log zero (blockHeader u np count :: specs) root)
    (len : specs.length = count.val) (member : MemberAddress log root interfaces i address)
    (bound : ((28, id :: address), (1 : F)) ∈ events)
    (record : ∃ tail, ((7, id :: 4 :: u :: tail), (1 : F)) ∈ events) (below : i.val < count.val) :
    Group (groupAt log slot Group root) ∧
      ∃ m, (groupAt log slot Group root).members[i.val]? = some m ∧
        m.former.index = d.slot id := by
  obtain ⟨tail, record⟩ := record
  obtain ⟨g, inGroup, m, mem, index⟩ := homed record bound ⟨root, interfaces, i, member⟩
  obtain ⟨root', x', rooted⟩ := families.rooted inGroup
  obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
  obtain ⟨i', address', ival, member', index'⟩ := rooted.members at_
  have same : address' = address := injective (index'.symm.trans (index.trans (addresses bound)))
  subst same
  obtain ⟨rfl, rfl, rfl⟩ := member'.eq good member
  subst ival
  have known : ∃ g, Group g ∧ ∃ x, Rooted log slot g _ x := ⟨g, inGroup, _, rooted⟩
  rw [groupAt, dite_eq_left known]
  obtain ⟨inGroup', x, rooted'⟩ := known.choose_spec
  have size := (rooted'.dims good opened).2.2
  have nonempty : known.choose.members ≠ [] := by
    intro none
    rw [none, List.length_nil] at size
    omega
  cases families.single inGroup' inGroup rooted' rooted nonempty
  obtain ⟨m', at', index''⟩ := rooted.former_eq good functional rooted' at_
  exact ⟨inGroup', m', at', index''.trans index⟩

end VLean.K.Nested.Formation.SourceGroup
