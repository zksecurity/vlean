import Proof.J0.AddressHeader
import Proof.K.History.Stage.DirectTypes.Root

/-! The coordinates of the constants of an installed block.

`Shape` relates the addresses of a block to each other. When one address of
the block opens under a known bound root, every other address of the block
opens under this root too, at the coordinates of its position in the block.
An auxiliary recursor has its position after the ordinary recursors. For this
the number of formers in the header of the block root must be the length of
the list of formers, which the encoder provides. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock SourceGroup RecursorRecord)
open EndToEnd.Recursors (AtRole Width Positions)
open Nested.Formation.SourceGroup (blockHeader)
open private Shape.rooted_under from Proof.K.History.Stage.DirectTypes.Root

variable {ids : Assignment} {log : Log} {p : PublicBlock} {bound : Digest}

/-- Each constant of the block opens under the bound root at its position. -/
structure Coordinates (ids : Assignment) (log : Log) (p : PublicBlock) (bound : Digest) : Prop where
  former : ∀ {i m}, p.original.members[i]? = some m →
    ∃ x : F, x.val = i ∧ AtRole log bound (ids.address m.former.index) 0 x
  ctor : ∀ {i j m k}, p.original.members[i]? = some m → m.ctors[j]? = some k →
    ∃ x : F, x.val = i ∧
      Absorb log zero [address![54, 1, x, ofNat j], bound] (ids.address k.index)
  recursor : ∀ {i r}, p.recursors[i]? = some r →
    ∃ x : F, x.val = i ∧ AtRole log bound (ids.address r.constant.index) 2 x

theorem Shape.coordinates (h : Shape ids log p) (good : ¬Bad log) (functional : Functional log)
    {x : Constant} (mem : x ∈ p.constants) (under : UnderRoot log bound (ids.address x.index))
    {root interfaces : Digest} {u np count : F} {specs : List Digest}
    (hashed : Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], root, interfaces] bound)
    (header : Absorb log zero (blockHeader u np count :: specs) root)
    (size : specs.length = count.val) :
    Coordinates ids log p bound ∧ p.original.members.length = count.val := by
  obtain ⟨root', interfaces', rooted, hashed', _⟩ := Shape.rooted_under good h mem under
  have eq := (blocks_of_absorb good hashed).symm.trans (blocks_of_absorb good hashed')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have len := (rooted.dims good header).2.2
  simp only [SourceGroup.ofBlock, List.length_map] at len
  have former {i : Nat} {m : Member} (at_ : p.original.members[i]? = some m) :
      ∃ x : F, x.val = i ∧ AtRole log bound (ids.address m.former.index) 0 x := by
    obtain ⟨y, a, pos, ⟨other, hashed', opened⟩, index⟩ := rooted.members (j := i)
      (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩)
      (by simp only [SourceGroup.ofBlock, List.getElem?_map, at_, Option.map_some])
    change m.former.index = _ at index
    cases Slot.CtorPositions.absorb_functional functional hashed hashed'
    exact ⟨y, pos, by rw [index, ids.address_slot]; exact opened⟩
  refine ⟨⟨former, ?_, ?_⟩, len.trans size⟩
  · intro i j m k at_ sub
    obtain ⟨y, pos, opened⟩ := former at_
    obtain ⟨y', other, parent, child⟩ := h.block.pairs m (List.mem_of_getElem? at_) sub
    obtain ⟨_, rfl, rfl⟩ := opened.unique good parent
    exact ⟨_, pos, child⟩
  · intro i r at_
    unfold PublicBlock.recursors at at_
    rcases Nat.lt_or_ge i p.original.members.length with inside | past
    · rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map,
        Option.map_eq_some_iff] at at_
      obtain ⟨m, at_, rfl⟩ := at_
      obtain ⟨y, pos, opened⟩ := former at_
      obtain ⟨_, _, _, z, _, place, parent, child⟩ := h.links.original m (List.mem_of_getElem? at_)
      obtain ⟨_, rfl, rfl⟩ := opened.unique good parent
      rcases place with ⟨_, rfl, _⟩ | ⟨_, _, wrong⟩
      · exact ⟨_, pos, child⟩
      · exact absurd wrong (by simp)
    · rw [List.getElem?_append_right (by simpa using past), List.length_map] at at_
      obtain ⟨m, first, n, num, _, k, _, z, width, place, parent, child⟩ := h.links.auxiliary at_
      obtain ⟨y, pos, opened⟩ := former first
      obtain ⟨_, rfl, rfl⟩ := opened.unique good parent
      cases width.unique good ⟨_, _, _, _, _, hashed, header⟩
      rcases place with ⟨_, _, wrong⟩ | ⟨above, _, place⟩
      · omega
      · have total := len.trans size
        exact ⟨z, by omega, child⟩

end VLean.K.History.Reuse

#print axioms VLean.K.History.Reuse.Shape.coordinates
