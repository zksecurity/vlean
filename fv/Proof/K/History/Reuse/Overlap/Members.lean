import Proof.K.History.Reuse.Overlap.Owner

/-! A common former fixes the ordered formers of both blocks. The recorded
fields and the pairs then fix the constructors, and the links fix the
recursors. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock SourceGroup SourceMember)
open Family.Parent (PairAt)
open Nested.Formation.SourceGroup (Rooted)
open Slot.CtorPositions (absorb_functional)

variable {ids : Assignment} {log : Log} {p p' : PublicBlock}

/-- Members with the same former and the same number of constructors. -/
structure SameMember (m m' : Member) : Prop where
  former : m.former.index = m'.former.index
  size : m.ctors.length = m'.ctors.length

/-- Both blocks list the same members in one order. -/
def SameMembers (p p' : PublicBlock) : Prop :=
  List.Forall₂ SameMember p.original.members p'.original.members

theorem pair_child_unique {f d d' : Digest} {j : Nat} (good : ¬Bad log)
    (functional : Functional log) (a : PairAt log f d j) (b : PairAt log f d' j) : d = d' := by
  obtain ⟨_, _, former, own⟩ := a
  obtain ⟨_, _, former', own'⟩ := b
  have eq := (blocks_of_absorb good former).symm.trans (blocks_of_absorb good former')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact absorb_functional functional own own'

theorem ctor_count_unique (good : ¬Bad log) {i i' a n c r a' n' c' r' : Nat}
    (same : ids.address i = ids.address i') (left : IndAt ids log i a n c r)
    (right : IndAt ids log i' a' n' c' r') : c = c' := by
  obtain ⟨_, _, _, _, left, _, _, rfl, _⟩ := left
  obtain ⟨_, _, _, _, right, _, _, rfl, _⟩ := right
  rw [← same] at right
  obtain ⟨_, eq⟩ := left.eq good right
  simp only [Family.DataFields.header] at eq
  simp_all

private theorem ofBlock_getElem? {B : Core.Families.Block} {j : Nat} {m : Member}
    (at_ : B.members[j]? = some m) : (SourceGroup.ofBlock B).members[j]? =
      some ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩ := by
  simp only [SourceGroup.ofBlock, List.getElem?_map, at_, Option.map_some]

theorem Shape.same_members (good : ¬Bad log) (functional : Functional log)
    (left : Shape ids log p) (right : Shape ids log p') {m m' : Member}
    (mem : m ∈ p.original.members) (mem' : m' ∈ p'.original.members)
    (same : ids.address m.former.index = ids.address m'.former.index) : SameMembers p p' := by
  obtain ⟨root, x, rooted⟩ := left.block.rooted
  obtain ⟨root', x', rooted'⟩ := right.block.rooted
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨j', at'⟩ := List.mem_iff_getElem?.mp mem'
  obtain ⟨_, a, _, opened, index⟩ := rooted.members (ofBlock_getElem? at_)
  obtain ⟨_, a', _, opened', index'⟩ := rooted'.members (ofBlock_getElem? at')
  dsimp only at index index'
  rw [index, index', ids.address_slot, ids.address_slot] at same
  subst same
  obtain ⟨rfl, rfl, _⟩ := opened.eq good opened'
  obtain ⟨_, _, _, specs, _, _, len, chain⟩ := rooted.header
  have size := (rooted'.dims good chain).2.2
  simp only [SourceGroup.ofBlock, List.length_map] at size len
  refine List.forall₂_iff_get.mpr ⟨by omega, ?_⟩
  intro i hi hi'
  have here := List.getElem?_eq_getElem hi
  have there := List.getElem?_eq_getElem hi'
  obtain ⟨o, found, former⟩ := rooted.former_eq good functional rooted' (ofBlock_getElem? here)
  cases (ofBlock_getElem? there).symm.trans found
  dsimp only at former
  refine ⟨former.symm, ?_⟩
  exact ctor_count_unique good (congrArg ids.address former.symm)
    (left.members.former _ (List.getElem_mem hi)) (right.members.former _ (List.getElem_mem hi'))

theorem SameMembers.get {j : Nat} {m : Member} (h : SameMembers p p')
    (at_ : p.original.members[j]? = some m) :
    ∃ m', p'.original.members[j]? = some m' ∧ SameMember m m' := by
  obtain ⟨len, all⟩ := List.forall₂_iff_get.mp h
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  exact ⟨_, List.getElem?_eq_getElem (len ▸ inside), all _ inside (len ▸ inside)⟩

end VLean.K.History.Reuse
