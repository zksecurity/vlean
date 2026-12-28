import Proof.EndToEnd.Readback.Recursors.Unprotected.Interface
import Proof.K.History.Stage.DirectTypes.Root
import Proof.K.History.Reuse.Shapes

/-! An auxiliary recursor has a positive member index.

The recursors of the original members come first in the interface root, so an
auxiliary follows at least one of them. All constants of a block have one
bound root. If the interface root under it lists only members of index zero,
then the block has no auxiliary recursor. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock RecursorRecord SourceGroup)
open EndToEnd.Recursors (AtRole)
open EndToEnd.Pins (ZeroMembers)
open Slot.CtorPositions (absorb_functional)
open private Shape.rooted_under from Proof.K.History.Stage.DirectTypes.Root

variable {ids : Assignment} {log : Log} {p : PublicBlock} {bound : Digest}

/-- The bound root of any constant of the block is that of its first former. -/
theorem Shape.first_under (good : ¬Bad log) (functional : Functional log) (h : Shape ids log p)
    {x : Constant} (mem : x ∈ p.constants) (under : UnderRoot log bound (ids.address x.index))
    {m : Member} (first : p.original.members[0]? = some m) :
    UnderRoot log bound (ids.address m.former.index) := by
  obtain ⟨root, interfaces, rooted, hashed, _⟩ := Shape.rooted_under good h mem under
  obtain ⟨i, a, _, ⟨other, hashed', opened⟩, index⟩ := rooted.members (j := 0)
    (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩)
    (by simp only [SourceGroup.ofBlock, List.getElem?_map, first, Option.map_some])
  change m.former.index = _ at index
  cases absorb_functional functional hashed hashed'
  rw [index, ids.address_slot]
  exact ⟨_, _, _, opened⟩

/-- The address of an auxiliary recursor has a positive member index under the
bound root of the first former. -/
theorem Links.auxiliary_positive (good : ¬Bad log) (h : Links ids log p) {i : Nat}
    {a : RecursorRecord} (at_ : p.auxiliary[i]? = some a) :
    ∃ m, p.original.members[0]? = some m ∧ ∃ (bound : Digest) (j : F), j ≠ 0 ∧
      UnderRoot log bound (ids.address m.former.index) ∧
      AtRole log bound (ids.address a.constant.index) 2 j := by
  obtain ⟨m, first, n, number, bound, count, _, j, width, position, parent, child⟩ := h.auxiliary at_
  obtain ⟨_, _, _, _, width', position', parent', _⟩ := h.original m (List.mem_of_getElem? first)
  obtain ⟨_, _, rfl⟩ := parent.unique good parent'
  cases width.unique good width'
  have some_ : 0 < count.val := by
    rcases position' with ⟨lt, _, _⟩ | ⟨_, _, bad⟩
    · exact Nat.zero_lt_of_lt lt
    · exact absurd bad (Nat.succ_ne_zero _).symm
  have after : count.val ≤ j.val := by
    rcases position with ⟨_, _, bad⟩ | ⟨le, _, _⟩
    · exact absurd (number.symm.trans bad) (Nat.succ_ne_zero _)
    · exact le
  refine ⟨m, first, bound, j, ?_, ⟨_, _, _, parent⟩, child⟩
  rintro rfl
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le some_ after)

/-- A block has no auxiliary recursors if the interface root of one of its
constants lists only members of index zero. -/
theorem Shape.auxiliary_nil (good : ¬Bad log) (functional : Functional log) (h : Shape ids log p)
    {x : Constant} (mem : x ∈ p.constants) (under : UnderRoot log bound (ids.address x.index))
    {header block root : Digest} (opened : blocks log bound = [header, block, root])
    (zeros : ZeroMembers log root) : p.auxiliary = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a inside
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨m, first, bound', j, positive, former, own⟩ := h.links.auxiliary_positive good at_
  cases (h.first_under good functional mem under first).eq good former
  obtain ⟨_, info, exposed, _⟩ := h.prefix_ a (List.mem_append_right _ inside)
  obtain ⟨coords, _, _, _, _, _, items, address, hashed, fold, y, among, same, _⟩ := exposed
  have eq := (blocks_of_absorb good own).symm.trans (blocks_of_absorb good address)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨⟨_, index, _⟩, rfl⟩ := eq
  have parts := opened.symm.trans (blocks_of_absorb good hashed)
  simp only [List.cons.injEq, and_true] at parts
  obtain ⟨_, _, rfl⟩ := parts
  have zero := zeros y.digest (by
    rw [blocks_of_absorb good fold.chain]
    exact List.mem_map_of_mem among)
  rw [blocks_of_absorb good (fold.opens y among), same] at zero
  exact positive (index.trans zero)

end VLean.K.History.Reuse

#print axioms VLean.K.History.Reuse.Shape.auxiliary_nil
