import Proof.J0.AddressHeader
import Proof.K.History.Reuse.Overlap

/-! Blocks under one bound root have the same addresses.

The address of a member opens to its coordinates and to a bound root, which
holds the block root and the interface root. Every constant of a block has the
bound root of its formers. So two blocks with constants under one bound root
have a common former, and `Shape.overlap_of_addressed` gives the rest. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock SourceGroup)
open EndToEnd.Recursors (AtRole)
open Nested.Formation.SourceGroup (Rooted)

variable {ids : Assignment} {log : Log} {p p' : PublicBlock} {bound bound' d f : Digest}

/-- The address opens to some coordinates under this bound root. -/
def UnderRoot (log : Log) (bound d : Digest) : Prop :=
  ∃ role i j : F, Absorb log zero [address![54, role, i, j], bound] d

theorem UnderRoot.eq (good : ¬Bad log) (a : UnderRoot log bound d) (b : UnderRoot log bound' d) :
    bound = bound' := by
  obtain ⟨_, _, _, a⟩ := a
  obtain ⟨_, _, _, b⟩ := b
  have eq := (blocks_of_absorb good a).symm.trans (blocks_of_absorb good b)
  simp only [List.cons.injEq, and_true] at eq
  exact eq.2

/-- A former and its children have one bound root. -/
theorem Owns.under (good : ¬Bad log) (own : Owns log f d) (former : UnderRoot log bound f) :
    UnderRoot log bound d := by
  cases own with
  | former => exact former
  | ctor pair =>
    obtain ⟨_, _, parent, child⟩ := pair
    cases former.eq good ⟨_, _, _, parent⟩
    exact ⟨_, _, _, child⟩
  | recursor link =>
    obtain ⟨_, _, _, _, _, _, parent, child⟩ := link
    cases former.eq good ⟨_, _, _, parent⟩
    exact ⟨_, _, _, child⟩

/-- The bound root of a constant is that of the block, and the block has a former. -/
private theorem Shape.rooted_under (good : ¬Bad log) (h : Shape ids log p) {x : Constant}
    (mem : x ∈ p.constants) (under : UnderRoot log bound (ids.address x.index)) :
    ∃ root interfaces, Rooted log ids.slot (SourceGroup.ofBlock p.original) root interfaces ∧
      Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], root, interfaces] bound ∧
      ∃ (j : Nat) (m : Member), p.original.members[j]? = some m := by
  obtain ⟨m, inside, own⟩ := h.owner mem
  obtain ⟨root, interfaces, rooted⟩ := h.block.rooted
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨i, a, _, ⟨other, hashed, opened⟩, index⟩ := rooted.members (j := j)
    (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩)
    (by simp only [SourceGroup.ofBlock, List.getElem?_map, at_, Option.map_some])
  change m.former.index = _ at index
  rw [index, ids.address_slot] at own
  cases under.eq good (own.under good ⟨_, _, _, opened⟩)
  exact ⟨root, interfaces, rooted, hashed, j, m, at_⟩

/-- Two blocks with constants under one bound root have a common former. -/
theorem Shape.shared_of_under (good : ¬Bad log) (functional : Functional log)
    (left : Shape ids log p) (right : Shape ids log p') {x y : Constant}
    (hx : x ∈ p.constants) (hy : y ∈ p'.constants)
    (here : UnderRoot log bound (ids.address x.index)) (there : UnderRoot log bound (ids.address y.index)) :
    ∃ c ∈ p.constants, ∃ d ∈ p'.constants, c.index = d.index := by
  obtain ⟨root, interfaces, rooted, hashed, j, m, at_⟩ := left.rooted_under good hx here
  obtain ⟨root', interfaces', rooted', hashed', _⟩ := right.rooted_under good hy there
  have eq := (blocks_of_absorb good hashed).symm.trans (blocks_of_absorb good hashed')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨_, found, same⟩ := rooted.former_eq good functional rooted' (j := j)
    (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩)
    (by simp only [SourceGroup.ofBlock, List.getElem?_map, at_, Option.map_some])
  simp only [SourceGroup.ofBlock, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨m', at', rfl⟩ := found
  exact ⟨_, mem_constants.mpr (.former at_), _, mem_constants.mpr (.former at'), same.symm⟩

end VLean.K.History.Reuse
