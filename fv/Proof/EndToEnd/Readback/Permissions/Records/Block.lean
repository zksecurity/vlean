import Proof.EndToEnd.Readback.Permissions.Records.Types
import Proof.K.History.Stage.DirectTypes.Root
import Proof.TermAdmission.PublicTermModel

/-! The block of a history at a committed root. It has one former with one
constructor, and the public records of the three members are in the
translated history. The rules of the recursor are not compared. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl J0 K K.Expressions Core.Admission Core.Families CoreSoundness TermAdmission
open Core.Families.Nested (PublicBlock SourceGroup)
open K.History (Assignment Batch Layout IndAt)
open K.History.Reuse
open K.Slot.CtorPositions (absorb_functional)
open ConLeche (Name ConstantInfo)
open private Shape.rooted_under from Proof.K.History.Stage.DirectTypes.Root

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {bound type ctor recursor : J0.Digest} {t c : Name}
  {pins : ConstantInfo × ConstantInfo × ConstantInfo} {b : Batch key params log}
  {q : PublicBlock} {ds : List Declaration} {e : Declaration}

/-- The only member of the block and its only constructor, at the committed slots. -/
structure Single (ids : Assignment) (q : PublicBlock) (type ctor recursor : J0.Digest)
    (m : Member) (k : Constructor) : Prop where
  members : q.original.members = [m]
  ctors : m.ctors = [k]
  former : m.former.index = ids.slot type
  ctor : k.index = ids.slot ctor
  recursor : m.recursor.index = ids.slot recursor

theorem Single.former_mem {m : Member} {k : Constructor} (s : Single ids q type ctor recursor m k) :
    m.former ∈ q.constants :=
  mem_constants.mpr (.former (j := 0) (by rw [s.members]; rfl))

theorem Single.ctor_mem {m : Member} {k : Constructor} (s : Single ids q type ctor recursor m k) :
    k.toConstant ∈ q.constants :=
  mem_constants.mpr (.ctor (j := 0) (i := 0) (m := m) (by rw [s.members]; rfl) (by rw [s.ctors]; rfl))

theorem Single.recursor_mem {m : Member} {k : Constructor} (s : Single ids q type ctor recursor m k) :
    m.recursor ∈ q.constants :=
  mem_constants.mpr (.recursor (j := 0) (by rw [s.members]; rfl))

/-- A placed block with a member at the committed former is this family. -/
theorem Committed.single (family : Committed log bound type ctor recursor t c pins)
    (former : ∃ cv caps, pins.1 = .indInfo cv caps) (good : ¬Bad log) (functional : Functional log)
    (placed : Placed b ids q) {x : Constant} (mem : x ∈ q.constants) (at_ : x.index = ids.slot type) :
    ∃ m k, Single ids q type ctor recursor m k := by
  obtain ⟨root, interfaces, spec, u, np, opened, header⟩ := family.root
  have under : UnderRoot log bound (ids.address x.index) := by
    rw [at_, ids.address_slot]
    exact ⟨_, _, _, family.former.own⟩
  obtain ⟨root', interfaces', rooted, opened', _⟩ := Shape.rooted_under good placed.shape mem under
  have eq := (blocks_of_absorb good opened').symm.trans (blocks_of_absorb good opened)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have len := (rooted.dims good (count := 1) (specs := [spec]) header).2.2
  simp only [SourceGroup.ofBlock, List.length_map, List.length_singleton] at len
  obtain ⟨m, only⟩ := List.length_eq_one_iff.mp len
  have inside : m ∈ q.original.members := by simp [only]
  obtain ⟨i, a, pos, ⟨_, rootAt, own⟩, index⟩ := rooted.members (j := 0)
    (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩)
    (by simp only [SourceGroup.ofBlock, only]; rfl)
  obtain rfl : i = 0 := Fin.ext pos
  cases absorb_functional functional opened rootAt
  cases absorb_functional functional own family.former.own
  change m.former.index = ids.slot type at index
  have count : m.ctors.length = 1 := by
    obtain ⟨_, _, _, _, _, exposed, info, fits, _⟩ := family.former.reading
    obtain ⟨_, _, same⟩ := former
    rw [same] at fits
    obtain ⟨u, np, ni, flag, rfl, _⟩ := fits
    have other : IndAt ids log m.former.index np.val ni.val 1 flag.val := by
      refine ⟨np, ni, 1, flag, ?_, rfl, rfl, rfl, rfl⟩
      rw [index, ids.address_slot]
      exact ⟨_, exposed, u, _, info⟩
    exact ctor_count_unique good rfl (placed.shape.members.former m inside) other
  obtain ⟨k, one⟩ := List.length_eq_one_iff.mp count
  refine ⟨m, k, only, one, index, ?_, ?_⟩
  · have pair := placed.shape.block.pairs m inside (j := 0) (k := k) (by rw [one]; rfl)
    rw [index, ids.address_slot] at pair
    have address : ids.address k.index = ctor := pair_child_unique good functional pair
      ⟨0, bound, family.former.own, family.ctor.own⟩
    rw [← address]
    exact (placed.slots.addressed k.toConstant (mem_constants.mpr
      (.ctor (j := 0) (i := 0) (m := m) (by rw [only]; rfl) (by rw [one]; rfl)))).symm
  · have link := placed.shape.links.original m inside
    rw [index, ids.address_slot] at link
    have address : ids.address m.recursor.index = recursor := link.child_unique good functional
      ⟨bound, 1, 0, 0, ⟨_, _, _, _, _, opened, header⟩, .inl ⟨by decide, rfl, rfl⟩,
        family.former.own, family.recursor.own⟩
    rw [← address]
    exact (placed.slots.addressed m.recursor
      (mem_constants.mpr (.recursor (j := 0) (by rw [only]; rfl)))).symm

/-- A presented block is a declaration of the history with these entries. -/
theorem entry_of_presents (here : Presents q e) (mem : e ∈ ds) {x : Constant} (at_ : x ∈ q.constants) :
    (x.index, x.name) ∈ historyEntries ds := by
  refine List.mem_flatMap.mpr ⟨e, mem, ?_⟩
  cases here with
  | ordinary empty =>
    simp only [PublicBlock.constants, empty, List.map_nil, List.append_nil, List.mem_map] at at_
    obtain ⟨y, hy, rfl⟩ := at_
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  | nested => exact List.mem_map.mpr ⟨x, at_, rfl⟩

private theorem prefix_empty {B : Core.Families.Block} :
    (PublicBlock.mk B []).recPrefix = B.recPrefix := by
  simp [PublicBlock.recPrefix, PublicBlock.recursors, Block.recPrefix, Block.constructorCount,
    List.map_map, Function.comp_def]

private def publicDeclaration (names : Names) : Declaration → ConLeche.Declaration
  | .point p => inputPoint names p
  | .quotient q => inputQuotient names q
  | .family b => inputFamily names b
  | .nested p => inputNested names p

private theorem translate_eq : translate ds =
    ds.reverse.map (publicDeclaration (inputNames ds)) := by
  unfold translate
  apply List.map_congr_left
  intro d _
  cases d <;> rfl

private theorem into (mem : e ∈ ds) {r : ConstantInfo}
    (hit : r ∈ (publicDeclaration (inputNames ds) e).constants) :
    r ∈ ConLeche.constantsOf (translate ds) := by
  rw [translate_eq]
  exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨e, List.mem_reverse.mpr mem, rfl⟩, hit⟩

/-- The public records of one member, except for the rules of its recursor. -/
theorem records_of_presents (here : Presents q e) (mem : e ∈ ds) {m : Member}
    (inside : m ∈ q.original.members) :
    let names := inputNames ds
    let records := ConLeche.constantsOf (translate ds)
    let value (arity : Nat) (x : Constant) := inputValue names x.name arity x.type
    (∃ caps, ConstantInfo.indInfo (value q.original.numUniverses m.former) caps ∈ records) ∧
    (∀ k ∈ m.ctors, ConstantInfo.ctorInfo (value q.original.numUniverses k.toConstant)
      q.original.numParams k.numFields m.former.name ∈ records) ∧
    ∃ isK rules, ConstantInfo.recInfo
      (value (q.original.numUniverses + q.original.large.toNat) m.recursor)
      (q.recPrefix + m.numIndices) q.recPrefix isK rules ∈ records := by
  cases here with
  | ordinary empty =>
    obtain ⟨B, aux⟩ := q
    dsimp only at empty inside
    subst empty
    rw [prefix_empty]
    refine ⟨⟨_, into mem (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨m, inside, rfl⟩)))⟩, fun k hk =>
      into mem (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨m, inside, List.mem_map.mpr ⟨k, hk, rfl⟩⟩))), _, _,
      into mem (List.mem_append_right _ (List.mem_map.mpr ⟨m, inside, rfl⟩))⟩
  | nested =>
    refine ⟨⟨_, into mem (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨m, inside, rfl⟩)))⟩, fun k hk =>
      into mem (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨m, inside, List.mem_map.mpr ⟨k, hk, rfl⟩⟩))), _, _,
      into mem (List.mem_append_right _ (List.mem_map.mpr
        ⟨⟨m.recursor, m.numIndices, _⟩, List.mem_append_left _ (List.mem_map.mpr ⟨m, inside, rfl⟩), rfl⟩))⟩

end VLean.EndToEnd.Permissions
