import Proof.J0.AddressHeader
import Proof.K.History.Reuse.Block

/-! Every constant of a block belongs to one former of the block. The
address of the constant determines the address of this former. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock RecursorRecord SourceGroup)
open EndToEnd.Recursors (Link Number AtRole)
open Family.Parent (PairAt)
open Nested.Formation.SourceGroup (Rooted)
open Slot.CtorPositions (absorb_functional)

variable {ids : Assignment} {log : Log} {p p' : PublicBlock} {d f f' : Digest}

/-- The address opens as the address of a former. -/
def IsFormer (log : Log) (f : Digest) : Prop := ∃ bound i, AtRole log bound f 0 i

/-- The address is the former or one of its children. -/
inductive Owns (log : Log) (f : Digest) : Digest → Prop where
  | former : Owns log f f
  | ctor {d j} : PairAt log f d j → Owns log f d
  | recursor {d n} : Link log f d n → Owns log f d

private theorem ctor_role {j : Nat} (h : PairAt log f d j) : ∃ bound i k,
    Absorb log zero [address![54, 1, i, k], bound] d := by
  obtain ⟨i, bound, _, own⟩ := h
  exact ⟨bound, i, _, own⟩

private theorem recursor_role {n : Number} (h : Link log f d n) :
    ∃ bound j, AtRole log bound d 2 j := by
  obtain ⟨bound, _, _, j, _, _, _, own⟩ := h
  exact ⟨bound, j, own⟩

private theorem former_ctor {j : Nat} (good : ¬Bad log) (a : IsFormer log d)
    (b : PairAt log f d j) : False := by
  obtain ⟨_, _, a⟩ := a
  obtain ⟨_, _, _, b⟩ := ctor_role b
  have eq := (blocks_of_absorb good a).symm.trans (blocks_of_absorb good b)
  simp only [List.cons.injEq] at eq
  exact absurd eq.1.2.2.2.2.2.1 (by decide)

private theorem former_recursor {n : Number} (good : ¬Bad log) (a : IsFormer log d)
    (b : Link log f d n) : False := by
  obtain ⟨_, _, a⟩ := a
  obtain ⟨_, _, b⟩ := recursor_role b
  exact absurd (a.unique good b).1 (by decide)

private theorem ctor_recursor {j : Nat} {n : Number} (good : ¬Bad log) (a : PairAt log f d j)
    (b : Link log f' d n) : False := by
  obtain ⟨_, _, _, a⟩ := ctor_role a
  obtain ⟨_, _, b⟩ := recursor_role b
  have eq := (blocks_of_absorb good a).symm.trans (blocks_of_absorb good b)
  simp only [List.cons.injEq] at eq
  exact absurd eq.1.2.2.2.2.2.1 (by decide)

/-- One address has one owner. -/
theorem Owns.former_unique (good : ¬Bad log) (functional : Functional log)
    (hf : IsFormer log f) (hf' : IsFormer log f') (h : Owns log f d) (h' : Owns log f' d) :
    f = f' := by
  cases h with
  | former => cases h' with
    | former => rfl
    | ctor b => exact (former_ctor good hf b).elim
    | recursor b => exact (former_recursor good hf b).elim
  | ctor a => cases h' with
    | former => exact (former_ctor good hf' a).elim
    | ctor b => exact a.former_unique good functional b
    | recursor b => exact (ctor_recursor good a b).elim
  | recursor a => cases h' with
    | former => exact (former_recursor good hf' a).elim
    | ctor b => exact (ctor_recursor good b a).elim
    | recursor b => exact (a.parent_unique good functional b).1

/-- The places of the constants of a public block. -/
inductive Place (p : PublicBlock) : Constant → Prop where
  | former {j : Nat} {m : Member} : p.original.members[j]? = some m → Place p m.former
  | ctor {j i : Nat} {m : Member} {k : Constructor} : p.original.members[j]? = some m →
      m.ctors[i]? = some k → Place p k.toConstant
  | recursor {j : Nat} {m : Member} : p.original.members[j]? = some m → Place p m.recursor
  | auxiliary {i : Nat} {a : RecursorRecord} : p.auxiliary[i]? = some a → Place p a.constant

theorem mem_constants {x : Constant} : x ∈ p.constants ↔ Place p x := by
  constructor
  · intro mem
    simp only [PublicBlock.constants, Block.entries, Block.formers, Block.constructors,
      Block.recursors, List.mem_append, List.mem_map, List.mem_flatMap] at mem
    rcases mem with ⟨_, (⟨⟨m, i⟩, at_, rfl⟩ | ⟨⟨m, i⟩, at_, ⟨k, j⟩, sub, rfl⟩) | ⟨⟨m, i⟩, at_, rfl⟩, rfl⟩ |
      ⟨a, mem, rfl⟩
    · exact .former (List.mem_zipIdx_iff_getElem?.mp at_)
    · exact .ctor (List.mem_zipIdx_iff_getElem?.mp at_) (List.mem_zipIdx_iff_getElem?.mp sub)
    · exact .recursor (List.mem_zipIdx_iff_getElem?.mp at_)
    · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
      exact .auxiliary at_
  · intro place
    simp only [PublicBlock.constants, Block.entries, Block.formers, Block.constructors,
      Block.recursors, List.mem_append, List.mem_map, List.mem_flatMap]
    cases place with
    | former at_ => exact .inl ⟨_, .inl (.inl ⟨⟨_, _⟩, List.mem_zipIdx_iff_getElem?.mpr at_, rfl⟩), rfl⟩
    | ctor at_ sub => exact .inl ⟨_, .inl (.inr ⟨⟨_, _⟩, List.mem_zipIdx_iff_getElem?.mpr at_,
        ⟨_, _⟩, List.mem_zipIdx_iff_getElem?.mpr sub, rfl⟩), rfl⟩
    | recursor at_ => exact .inl ⟨_, .inr ⟨⟨_, _⟩, List.mem_zipIdx_iff_getElem?.mpr at_, rfl⟩, rfl⟩
    | auxiliary at_ => exact .inr ⟨_, List.mem_of_getElem? at_, rfl⟩

theorem Shape.isFormer (h : Shape ids log p) {m : Member} (mem : m ∈ p.original.members) :
    IsFormer log (ids.address m.former.index) := by
  obtain ⟨_, _, rooted⟩ := h.block.rooted
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨i, _, _, ⟨bound, _, opened⟩, index⟩ := rooted.members (j := j)
    (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩) (by
      simp only [SourceGroup.ofBlock, List.getElem?_map, at_, Option.map_some])
  change m.former.index = _ at index
  rw [index, ids.address_slot]
  exact ⟨bound, i, opened⟩

/-- Every constant of the block belongs to one of its formers. -/
theorem Shape.owner (h : Shape ids log p) {x : Constant} (mem : x ∈ p.constants) :
    ∃ m ∈ p.original.members, Owns log (ids.address m.former.index) (ids.address x.index) := by
  cases mem_constants.mp mem with
  | former at_ => exact ⟨_, List.mem_of_getElem? at_, .former⟩
  | ctor at_ sub => exact ⟨_, List.mem_of_getElem? at_,
      .ctor (h.block.pairs _ (List.mem_of_getElem? at_) sub)⟩
  | recursor at_ => exact ⟨_, List.mem_of_getElem? at_,
      .recursor (h.links.original _ (List.mem_of_getElem? at_))⟩
  | auxiliary at_ =>
    obtain ⟨m, first, _, _, link⟩ := h.links.auxiliary at_
    exact ⟨m, List.mem_of_getElem? first, .recursor link⟩

/-- Blocks with a common address have a common former. -/
theorem Shape.common_former (good : ¬Bad log) (functional : Functional log)
    (left : Shape ids log p) (right : Shape ids log p') {x y : Constant}
    (hx : x ∈ p.constants) (hy : y ∈ p'.constants)
    (same : ids.address x.index = ids.address y.index) :
    ∃ m ∈ p.original.members, ∃ m' ∈ p'.original.members,
      ids.address m.former.index = ids.address m'.former.index := by
  obtain ⟨m, mem, own⟩ := left.owner hx
  obtain ⟨m', mem', own'⟩ := right.owner hy
  rw [← same] at own'
  exact ⟨m, mem, m', mem', own.former_unique good functional (left.isFormer mem)
    (right.isFormer mem') own'⟩

end VLean.K.History.Reuse
