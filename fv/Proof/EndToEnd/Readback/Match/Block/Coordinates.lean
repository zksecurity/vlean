import Proof.EndToEnd.Readback.Block
import Proof.K.Slot.FamilyIds.Address

/-! The coordinates of the members of an inspected block.

The parser numbers the formers, the constructors of each former and the
recursors from zero. So the member list is sorted by the role, the index and
the ordinal, which is the order that the interface root of a block has. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl
open K.Slot.FamilyIds (Coords Before)
open BlockMembers
open private BlockShape.members rawRecursor from Proof.EndToEnd.Encoder.Declaration
open private map_ctor_fields map_rec_fields from Proof.EndToEnd.BlockMembers.Fields

/-- The coordinates that the hashes of a member hold. -/
def Member.coords (m : Member) : Coords := (ofNat m.role, ofNat m.i, ofNat m.j)

/-- The coordinates in the log are the numbers of the parser, without a wrap. -/
theorem Member.Fits.coords {m : Member} (h : m.Fits) :
    m.coords.1.val = m.role ∧ m.coords.2.1.val = m.i ∧ m.coords.2.2.val = m.j := by
  have eq : [(ofNat m.role).val, (ofNat m.i).val, (ofNat m.j).val] = [m.role, m.i, m.j] := h
  simp only [List.cons.injEq, and_true] at eq
  exact eq

/-- The order of the parser. -/
def Member.Earlier (x y : Member) : Prop :=
  x.role < y.role ∨ (x.role = y.role ∧ (x.i < y.i ∨ (x.i = y.i ∧ x.j < y.j)))

theorem Member.Earlier.before {x y : Member} (h : x.Earlier y) (hx : x.Fits) (hy : y.Fits) :
    Before x.coords y.coords := by
  obtain ⟨xr, xi, xj⟩ := hx.coords
  obtain ⟨yr, yi, yj⟩ := hy.coords
  rcases h with h | ⟨role, h | ⟨index, h⟩⟩
  · exact .inl (by rw [xr, yr]; exact h)
  · exact .inr ⟨congrArg ofNat role, .inl (by rw [xi, yi]; exact h)⟩
  · exact .inr ⟨congrArg ofNat role, .inr ⟨congrArg ofNat index, by rw [xj, yj]; exact h⟩⟩

/-- The numbers of the members, by their positions in the block. -/
structure BlockShape.Numbered (b : BlockShape) : Prop where
  formers : b.formers.map Member.fields = (List.range b.formers.length).map fun i => [0, i, 0]
  groups : b.constructors.length = b.formers.length
  constructors : ∀ {i cs}, b.constructors[i]? = some cs →
    cs.map Member.fields = (List.range cs.length).map fun j => [1, i, j]
  recursors : b.recursors.map Member.fields = (List.range b.recursors.length).map fun i => [2, i, 0]
  enough : b.formers.length ≤ b.recursors.length

theorem inspectBlock_numbered {records : List ConLeche.ConstantInfo} {params : Nat}
    {b : BlockShape} (run : inspectBlock records params = some b) : b.Numbered := by
  obtain ⟨_, _, le, hf, hc, _, first, originals, extra, _, ho, he, hr⟩ := inspect_eq run
  have count : b.formers.length = (typeRecords records).length := by
    rw [hf, BlockMembers.formers, List.length_map, List.length_zipIdx]
  have recs := map_rec_fields (first := first) ho he
  have total : b.recursors.length = (recRecords records).length := by
    have eq := congrArg List.length recs
    simp only [List.length_map, List.length_range] at eq
    rw [hr, eq, Nat.add_sub_cancel' le]
  refine ⟨?_, ?_, ?_, ?_, by omega⟩
  · rw [count, hf]
    refine Eq.trans ?_ (map_former_index (typeRecords records) fun i => [0, i, 0])
    simp only [BlockMembers.formers, List.map_map]
    rfl
  · rw [hc, hf, List.length_map]
  · intro i cs found
    rw [hc, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨t, at_, rfl⟩ := found
    have index : t.i = i := by
      have eq := congrArg (fun xs => xs[i]?) (map_former_index (typeRecords records) id)
      simp only [List.getElem?_map, at_, Option.map_some] at eq
      obtain ⟨_, eq, same⟩ := Option.map_eq_some_iff.mp eq.symm
      change _ = t.i at same
      rw [← same, (List.getElem?_eq_some_iff.mp eq).2.symm, List.getElem_range]
      rfl
    rw [map_ctor_fields, index, ctorMembers, List.length_map, List.length_zipIdx]
  · rw [total, hr, recs, Nat.add_sub_cancel' le]

private theorem numbered_at {xs : List Member} {n : Nat} {g : Nat → List Nat} (h :
    xs.map Member.fields = (List.range n).map g) {i : Nat} {m : Member}
    (found : xs[i]? = some m) : m.fields = g i := by
  have eq := congrArg (fun ys => ys[i]?) h
  simp only [List.getElem?_map, found, Option.map_some] at eq
  obtain ⟨_, eq, same⟩ := Option.map_eq_some_iff.mp eq.symm
  rw [← same, (List.getElem?_eq_some_iff.mp eq).2.symm, List.getElem_range]

private theorem fields_iff {m : Member} {r i j : Nat} (h : m.fields = [r, i, j]) :
    m.role = r ∧ m.i = i ∧ m.j = j := by
  simpa only [Member.fields, List.cons.injEq, and_true] using h

variable {b : BlockShape} {m : Member} {i j : Nat}

theorem BlockShape.Numbered.former (h : b.Numbered) (found : b.formers[i]? = some m) :
    m.role = 0 ∧ m.i = i ∧ m.j = 0 := fields_iff (numbered_at h.formers found)

theorem BlockShape.Numbered.constructor (h : b.Numbered) {cs : List Member}
    (group : b.constructors[i]? = some cs) (found : cs[j]? = some m) :
    m.role = 1 ∧ m.i = i ∧ m.j = j := fields_iff (numbered_at (h.constructors group) found)

theorem BlockShape.Numbered.recursor (h : b.Numbered) (found : b.recursors[i]? = some m) :
    m.role = 2 ∧ m.i = i ∧ m.j = 0 := fields_iff (numbered_at h.recursors found)

private theorem constructor_of_mem (h : b.Numbered) {m : Member} (mem : m ∈ b.constructors.flatten) :
    m.role = 1 := by
  obtain ⟨cs, group, mem⟩ := List.mem_flatten.mp mem
  obtain ⟨i, group⟩ := List.mem_iff_getElem?.mp group
  obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
  exact (h.constructor group found).1

/-- The role of a member is one of the three roles of a block. -/
theorem BlockShape.Numbered.role (h : b.Numbered) (mem : m ∈ BlockShape.members b) : m.role < 3 := by
  change m ∈ b.formers ++ b.constructors.flatten ++ b.recursors at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
      have := (h.former found).1
      omega
    · have := constructor_of_mem h mem
      omega
  · obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    have := (h.recursor found).1
    omega

private theorem sorted_of_at {xs : List Member}
    (h : ∀ {i j : Nat} {x y : Member}, i < j → xs[i]? = some x → xs[j]? = some y → x.Earlier y) :
    xs.Pairwise Member.Earlier :=
  List.pairwise_iff_getElem.mpr fun _ _ hi hj lt =>
    h lt (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

/-- The member list is in the order of the interface root. -/
theorem BlockShape.Numbered.sorted (h : b.Numbered) :
    (BlockShape.members b).Pairwise Member.Earlier := by
  change (b.formers ++ b.constructors.flatten ++ b.recursors).Pairwise Member.Earlier
  have fs {m} (mem : m ∈ b.formers) : m.role = 0 := by
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    exact (h.former found).1
  have rs {m} (mem : m ∈ b.recursors) : m.role = 2 := by
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    exact (h.recursor found).1
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_, List.pairwise_flatten.mpr ⟨?_, ?_⟩, ?_⟩,
    ?_, ?_⟩
  · refine sorted_of_at fun lt hx hy => ?_
    obtain ⟨xr, xi, _⟩ := h.former hx
    obtain ⟨yr, yi, _⟩ := h.former hy
    exact .inr ⟨xr.trans yr.symm, .inl (by omega)⟩
  · intro cs group
    obtain ⟨i, group⟩ := List.mem_iff_getElem?.mp group
    refine sorted_of_at fun lt hx hy => ?_
    obtain ⟨xr, xi, xj⟩ := h.constructor group hx
    obtain ⟨yr, yi, yj⟩ := h.constructor group hy
    exact .inr ⟨xr.trans yr.symm, .inr ⟨xi.trans yi.symm, by omega⟩⟩
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj lt x hx y hy => ?_
    obtain ⟨_, hx⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨_, hy⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨xr, xi, _⟩ := h.constructor (List.getElem?_eq_getElem hi) hx
    obtain ⟨yr, yi, _⟩ := h.constructor (List.getElem?_eq_getElem hj) hy
    exact .inr ⟨xr.trans yr.symm, .inl (by omega)⟩
  · intro x hx y hy
    have := fs hx
    have := constructor_of_mem h hy
    exact .inl (by omega)
  · refine sorted_of_at fun lt hx hy => ?_
    obtain ⟨xr, xi, _⟩ := h.recursor hx
    obtain ⟨yr, yi, _⟩ := h.recursor hy
    exact .inr ⟨xr.trans yr.symm, .inl (by omega)⟩
  · intro x hx y hy
    have := rs hy
    rcases List.mem_append.mp hx with hx | hx
    · have := fs hx
      exact .inl (by omega)
    · have := constructor_of_mem h hx
      exact .inl (by omega)

end VLean.EndToEnd.Encoder
