import Proof.EndToEnd.BlockMembers.Parse
import Mathlib.Data.List.Nodup

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche
open private BlockShape.members rawRecursor from Proof.EndToEnd.Encoder.Declaration

namespace BlockMembers

theorem map_former_index {α : Type} (types : List ConstantInfo) (f : Nat → α) :
    (formers types).map (fun t => f t.i) = (List.range types.length).map f := by
  unfold formers
  rw [List.map_map]
  change types.zipIdx.map (f ∘ Prod.snd) = _
  rw [← List.map_map, List.zipIdx_map_snd, List.range_eq_range']

theorem map_former_record (types : List ConstantInfo) :
    (formers types).map Member.record = types := by
  unfold formers
  rw [List.map_map]
  exact List.zipIdx_map_fst 0 types

theorem map_ctor_record (ctors : List ConstantInfo) (t : Member) :
    (ctorMembers ctors t).map Member.record = ctorsOf ctors t.cv.name := by
  unfold ctorMembers
  rw [List.map_map]
  exact List.zipIdx_map_fst 0 _

private theorem map_ctor_fields (ctors : List ConstantInfo) (t : Member) :
    (ctorMembers ctors t).map Member.fields =
      (List.range (ctorsOf ctors t.cv.name).length).map (fun j => [1, t.i, j]) := by
  unfold ctorMembers
  rw [List.map_map]
  change (ctorsOf ctors t.cv.name).zipIdx.map ((fun j => [1, t.i, j]) ∘ Prod.snd) = _
  rw [← List.map_map, List.zipIdx_map_snd, List.range_eq_range']

private theorem map_rec_fields {types recs : List ConstantInfo} {first : ConstantInfo}
    {originals extra : List Member}
    (ho : (formers types).mapM (fun t => rawRecursor recs t.i (originalName t)) =
      some originals)
    (he : (List.range (recs.length - types.length)).mapM
        (fun j => rawRecursor recs (types.length + j) (extraName first j)) = some extra) :
    (originals ++ extra).map Member.fields =
      (List.range (types.length + (recs.length - types.length))).map (fun i => [2, i, 0]) := by
  rw [List.map_append, eq_map_of_mapM ho (fun _ _ h => (rawRecursor_spec h).2.2),
    eq_map_of_mapM he (fun _ _ h => (rawRecursor_spec h).2.2), map_former_index types (fun i => [2, i, 0])]
  simp only [List.range_eq_range']
  have shifted : (List.range' 0 (recs.length - types.length)).map
      (fun j => [2, types.length + j, 0]) =
      (List.range' types.length (recs.length - types.length)).map (fun i => [2, i, 0]) := by
    conv => rhs; rw [← Nat.add_zero types.length, ← List.map_add_range', List.map_map]
    simp
  rw [shifted, ← List.map_append]
  exact congrArg (List.map fun i => [2, i, 0]) (by simpa using List.range'_append_1 (s := 0))

private theorem indexed_fields_nodup (role i n : Nat) :
    ((List.range n).map (fun j => [role, i, j])).Nodup :=
  List.nodup_range.map (fun _ _ h => by simpa using h)

private theorem ctor_fields_nodup (types ctors : List ConstantInfo) :
    (((formers types).flatMap (ctorMembers ctors)).map Member.fields).Nodup := by
  rw [List.map_flatMap]
  apply List.nodup_flatMap.mpr
  constructor
  · intro t _
    rw [map_ctor_fields]
    exact indexed_fields_nodup 1 t.i _
  · have hi : ((formers types).map Member.i).Nodup := by
      change ((formers types).map fun t => id t.i).Nodup
      rw [map_former_index types id]
      simpa using (List.nodup_range (n := types.length))
    rw [List.Nodup, List.pairwise_map] at hi
    apply hi.imp
    intro t u htu
    apply List.disjoint_left.mpr
    change ∀ ⦃a⦄, a ∈ (ctorMembers ctors t).map Member.fields →
      a ∉ (ctorMembers ctors u).map Member.fields
    rw [map_ctor_fields, map_ctor_fields]
    intro fields ht hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨k, _, eq⟩ := List.mem_map.mp hu
    exact htu (by simpa using (List.cons.inj (List.cons.inj eq).2).1.symm)

private theorem nodup_append_of_role {xs ys : List (List Nat)} {r s : Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hne : r ≠ s)
    (rx : ∀ a ∈ xs, a.head? = some r)
    (ry : ∀ a ∈ ys, a.head? = some s) : (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨hx, hy, ?_⟩
  intro a ha b hb eq
  subst b
  exact hne (Option.some.inj ((rx a ha).symm.trans (ry a hb)))

end BlockMembers

open BlockMembers

/-- Each member in a successful block parse has unique address fields. -/
theorem inspectBlock_members_fields_nodup {records : List ConstantInfo} {params : Nat}
    {b : BlockShape} (run : inspectBlock records params = some b) :
    ((BlockShape.members b).map Member.fields).Nodup := by
  obtain ⟨_, _, _, hf, hc, _, first, originals, extra, _, ho, he, hr⟩ := inspect_eq run
  let types := typeRecords records
  let ctors := ctorRecords records
  let recs := recRecords records
  have fs : (b.formers.map Member.fields) =
      (List.range types.length).map (fun i => [0, i, 0]) := by
    rw [hf]
    change (formers types).map Member.fields = _
    rw [show (formers types).map Member.fields = (formers types).map (fun t => [0, t.i, 0])
      by simp only [formers, List.map_map]; rfl]
    exact map_former_index types (fun i => [0, i, 0])
  have cs : (b.constructors.flatten.map Member.fields) =
      ((formers types).flatMap (ctorMembers ctors)).map Member.fields := by rw [hc]; rfl
  have rs : b.recursors.map Member.fields =
      (List.range (types.length + (recs.length - types.length))).map (fun i => [2, i, 0]) := by
    rw [hr]
    exact map_rec_fields (first := first) ho he
  have fn : (b.formers.map Member.fields).Nodup := by
    rw [fs]
    exact List.nodup_range.map (fun _ _ h => by simpa using h)
  have cn := cs ▸ ctor_fields_nodup types ctors
  have rn : (b.recursors.map Member.fields).Nodup := by
    rw [rs]
    exact List.nodup_range.map (fun _ _ h => by simpa using h)
  have fr : ∀ a ∈ b.formers.map Member.fields, a.head? = some 0 := by
    rw [fs]
    simp
  have cr : ∀ a ∈ b.constructors.flatten.map Member.fields, a.head? = some 1 := by
    rw [cs, List.map_flatMap]
    intro a ha
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp ha
    rw [map_ctor_fields] at ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    rfl
  have rr : ∀ a ∈ b.recursors.map Member.fields, a.head? = some 2 := by
    rw [rs]
    simp
  change ((b.formers ++ b.constructors.flatten ++ b.recursors).map Member.fields).Nodup
  simp only [List.map_append]
  refine List.nodup_append.mpr ⟨nodup_append_of_role fn cn (by decide) fr cr, rn, ?_⟩
  intro a ha x hx eq
  subst x
  rcases List.mem_append.mp ha with ha | ha
  · cases (fr a ha).symm.trans (rr a hx)
  · cases (cr a ha).symm.trans (rr a hx)

/-- Equal address fields of parsed members identify the same member. -/
theorem inspectBlock_member_eq_of_fields_eq {records : List ConstantInfo} {params : Nat}
    {b : BlockShape} (run : inspectBlock records params = some b) {m n : Member}
    (hm : m ∈ (BlockShape.members b)) (hn : n ∈ (BlockShape.members b)) (heq : m.fields = n.fields) : m = n :=
  List.inj_on_of_nodup_map (inspectBlock_members_fields_nodup run) hm hn heq

end VLean.EndToEnd.Encoder
