import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Auto.Table
import Proof.K.History.Reuse.Shapes

/-! The block that declares the slot of node 9640.

The address of this slot opens to the interface of an inductive type with four
constructors, and its block root has one member. The interface of the first
recursor has three motives, one for the type and two for the containers of the
nested occurrence. A block without auxiliaries has one motive here, so the
block is nested. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb)
open K.History (Assignment IndAt CtorAt RecAt CountAt BlockEvidence)
open K.History.Reuse (Shape)
open Core.Families (Member Constructor Constant)
open Core.Families.Nested (PublicBlock SourceGroup)
open K.Nested.Formation.SourceGroup (Rooted MemberAddress)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
include replay good

/-- The interface that the slot of `Lean.Syntax` exposes. -/
private theorem syntax_exposed {info : J0.Digest}
    (exposed : K.Slot.FamilyIds.Exposes log (ids.address (ids.slot (arena 9640).toList)) info) :
    info = (arena 9253).toList := by
  rw [ids.address_slot] at exposed
  exact (auto_exposed replay good (syntax_address replay good) exposed).1 rfl rfl rfl

theorem syntax_ind {p n c flag : Nat} (h : IndAt ids log (ids.slot (arena 9640).toList) p n c flag) :
    c = 4 := by
  obtain ⟨np, ni, nc, rf, ⟨info, exposed, u, rest, opened⟩, _, _, rfl, _⟩ := h
  rw [syntax_exposed replay good exposed] at opened
  have eq := (List.cons.inj ((blocks_of_absorb good opened).symm.trans (syntax_info replay good))).1
  simp only [Family.DataFields.header, List.cons_append, List.cons.injEq] at eq
  rw [eq.2.2.2.2.1]
  rfl

theorem syntax_not_ctor {p n : Nat} : ¬CtorAt ids log (ids.slot (arena 9640).toList) p n := by
  rintro ⟨np, nf, ⟨info, exposed, u, rest, opened⟩, _⟩
  rw [syntax_exposed replay good exposed] at opened
  have eq := (List.cons.inj ((blocks_of_absorb good opened).symm.trans (syntax_info replay good))).1
  exact absurd (List.cons.inj eq).1 (by decide)

theorem syntax_not_rec {p pre n : Nat} {k : Bool} :
    ¬RecAt ids log (ids.slot (arena 9640).toList) p pre n k := by
  rintro ⟨info, exposed, _, _, _, _, _, ⟨_, _, _, _, _, opened⟩, _⟩
  rw [syntax_exposed replay good exposed] at opened
  have eq := (List.cons.inj ((blocks_of_absorb good opened).symm.trans (syntax_info replay good))).1
  exact absurd (List.cons.inj eq).1 (by decide)

/-- The constant of a placed block at this slot is an inductive type. -/
theorem syntax_member {p : PublicBlock} (shape : Shape ids log p) {c : Constant}
    (mem : c ∈ p.constants) (index : c.index = ids.slot (arena 9640).toList) :
    ∃ m ∈ p.original.members, m.former.index = ids.slot (arena 9640).toList := by
  have recursor : ∀ r ∈ p.recursors, r.constant.index ≠ ids.slot (arena 9640).toList := by
    intro r hr eq
    obtain ⟨k, at_⟩ := shape.prefix_ r hr
    rw [eq] at at_
    exact syntax_not_rec replay good at_
  rcases List.mem_append.mp mem with original | auxiliary
  · obtain ⟨e, hit, rfl⟩ := List.mem_map.mp original
    rcases List.mem_append.mp hit with others | last
    · rcases List.mem_append.mp others with former | ctor
      · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp former
        exact ⟨m, List.fst_mem_of_mem_zipIdx listed, index⟩
      · obtain ⟨⟨m, i⟩, listed, inside⟩ := List.mem_flatMap.mp ctor
        obtain ⟨⟨k, n⟩, kth, rfl⟩ := List.mem_map.mp inside
        have at_ := shape.members.ctor m (List.fst_mem_of_mem_zipIdx listed) k
          (List.fst_mem_of_mem_zipIdx kth)
        exact (syntax_not_ctor replay good (index ▸ at_)).elim
    · obtain ⟨⟨m, i⟩, listed, rfl⟩ := List.mem_map.mp last
      exact (recursor _ (List.mem_append_left _
        (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx listed))) index).elim
  · obtain ⟨a, hit, rfl⟩ := List.mem_map.mp auxiliary
    exact (recursor a (List.mem_append_right _ hit) index).elim

/-- The block root of the slot has one member and no parameters or universes. -/
theorem syntax_dims {p : PublicBlock} (shape : Shape ids log p) {m : Member}
    (mem : m ∈ p.original.members) (index : m.former.index = ids.slot (arena 9640).toList) :
    p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧ p.original.members = [m] := by
  obtain ⟨root, interfaces, rooted⟩ := shape.block.rooted
  obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
  obtain ⟨i, address, _, ⟨bound, hashed, opened⟩, slot⟩ :=
    rooted.members (j := j) (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩) (by
      simp [SourceGroup.ofBlock, at_])
  obtain rfl := ids.distinct (index.symm.trans slot)
  have eq := (blocks_of_absorb good opened).symm.trans (syntax_address replay good)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨_, rfl⟩ := eq
  have eq := (blocks_of_absorb good hashed).symm.trans (syntax_bound replay good)
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨_, rfl, _⟩ := eq
  obtain ⟨u, np, count, specs, hu, hn, len, chain⟩ := rooted.header
  have eq := (blocks_of_absorb good chain).symm.trans (syntax_root replay good)
  simp only [K.Nested.Formation.SourceGroup.blockHeader, List.cons.injEq, and_true, true_and] at eq
  obtain ⟨⟨rfl, rfl, _⟩, rfl⟩ := eq
  simp only [SourceGroup.ofBlock, List.length_map, List.length_singleton] at hu hn len
  obtain ⟨m', single⟩ := List.length_eq_one_iff.mp len.symm
  refine ⟨hu.symm, hn.symm, ?_⟩
  rw [single, List.mem_singleton] at mem
  rw [single, mem]

/-- The address of the first recursor of the block. -/
private theorem recursor_address {child : J0.Digest}
    (link : Recursors.Link log (arena 9640).toList child 0) :
    blocks log child = [address![54, 2, 0, 0], (arena 9639).toList] := by
  obtain ⟨bound, k, i, j, _, positions, parent, own⟩ := link
  have eq := (blocks_of_absorb good parent).symm.trans (syntax_address replay good)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  rcases positions with ⟨_, rfl, _⟩ | ⟨_, _, impossible⟩
  · exact blocks_of_absorb good own
  · exact absurd impossible (by simp)

/-- **The block is nested**: with no auxiliaries its recursor would have one
motive and four minor premises, and the committed one has three and seven. -/
theorem syntax_nested {p : PublicBlock} (shape : Shape ids log p) {m : Member}
    (mem : m ∈ p.original.members) (index : m.former.index = ids.slot (arena 9640).toList) :
    p.auxiliary ≠ [] := by
  intro none
  obtain ⟨_, params, single⟩ := syntax_dims replay good shape mem index
  have count := syntax_ind replay good (index ▸ shape.members.former m mem)
  have link := shape.links.original m mem
  rw [index, ids.address_slot] at link
  have recursors : p.recursors =
      [⟨m.recursor, m.numIndices, m.ctors.map fun k => ⟨k.index, k.numFields, k.rhs⟩⟩] := by
    rw [PublicBlock.recursors, none, single]
    rfl
  obtain ⟨_, info, exposed, np, ni, motives, minors, isK, ⟨_, _, _, _, _, opened⟩, _, pre, _, _⟩ :=
    shape.prefix_ _ (by rw [recursors]; exact List.mem_singleton_self _)
  obtain rfl := (auto_exposed replay good (recursor_address replay good link) exposed).2.2 rfl rfl rfl
  obtain ⟨_, row⟩ := recursor_info replay good
  have eq := (List.cons.inj ((blocks_of_absorb good opened).symm.trans row)).1
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨_, rfl, _, rfl, rfl, _⟩ := eq
  rw [PublicBlock.recPrefix, recursors, params] at pre
  simp only [List.length_singleton, List.map_cons, List.map_nil, List.length_map, count,
    List.sum_cons, List.sum_nil] at pre
  exact absurd pre (by decide)

/-- The first constructor of the block has the address of `missing`, that is
role one at coordinates zero, and no fields. -/
theorem missing_ctor {p : PublicBlock} (shape : Shape ids log p) {m : Member}
    (mem : m ∈ p.original.members) (index : m.former.index = ids.slot (arena 9640).toList) :
    ∃ k : Constructor, m.ctors[0]? = some k ∧ k.numFields = 0 ∧
      Absorb log J0.zero [address![54, 1, 0, 0], (arena 9639).toList] (ids.address k.index) := by
  have count := syntax_ind replay good (index ▸ shape.members.former m mem)
  have at_ : m.ctors[0]? = some (m.ctors[0]'(by omega)) := List.getElem?_eq_getElem _
  generalize m.ctors[0]'(by omega) = k at at_
  obtain ⟨member, payload, former, ctor⟩ := shape.block.pairs m mem at_
  rw [index, ids.address_slot] at former
  have eq := (blocks_of_absorb good former).symm.trans (syntax_address replay good)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨np, nf, ⟨info, exposed, u, rest, opened⟩, _, fields⟩ :=
    shape.members.ctor m mem k (List.mem_of_getElem? at_)
  obtain rfl := (auto_exposed replay good (blocks_of_absorb good ctor) exposed).2.1 rfl rfl rfl
  have eq := (List.cons.inj ((blocks_of_absorb good opened).symm.trans (missing_info replay good))).1
  simp only [Family.DataFields.header, List.cons_append, List.cons.injEq] at eq
  obtain ⟨_, _, _, rfl, _⟩ := eq
  exact ⟨k, at_, fields.symm, ctor⟩

end VLean.EndToEnd.Pins
