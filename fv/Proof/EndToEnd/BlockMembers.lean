import Proof.EndToEnd.Encoder
import Proof.EndToEnd.BlockMembers.Fields
import Std.Data.String.ToNat

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche
open private BlockShape.members rawRecursor from Proof.EndToEnd.Encoder.Declaration
open BlockMembers

private theorem names_filter_nodup {records : List ConstantInfo} {p : ConstantInfo → Bool}
    (hn : (records.map ConstantInfo.name).Nodup) :
    ((records.filter p).map ConstantInfo.name).Nodup :=
  hn.sublist (List.filter_sublist.map _)

private theorem map_member_names (ms : List Member) :
    (ms.map Member.record).map ConstantInfo.name = ms.map (fun m => m.cv.name) :=
  List.map_map ..

private theorem ctor_groups_nodup {types ctors : List ConstantInfo}
    (ht : (types.map ConstantInfo.name).Nodup) (hc : ctors.Nodup) :
    (((formers types).flatMap (ctorMembers ctors)).map Member.record).Nodup := by
  rw [List.map_flatMap]
  apply List.nodup_flatMap.mpr
  constructor
  · intro t _
    rw [map_ctor_record]
    exact hc.sublist List.filter_sublist
  · have hn : ((formers types).map fun t => t.cv.name).Nodup := by
      rwa [← map_member_names, map_former_record]
    rw [List.Nodup, List.pairwise_map] at hn
    apply hn.imp
    intro t u htu
    apply List.disjoint_left.mpr
    change ∀ ⦃r⦄, r ∈ (ctorMembers ctors t).map Member.record →
      r ∉ (ctorMembers ctors u).map Member.record
    rw [map_ctor_record, map_ctor_record]
    intro r ht hu
    have mt := (List.mem_filter.mp ht).2
    have mu := (List.mem_filter.mp hu).2
    cases r <;> simp [ctorsOf] at ht
    rename_i parent
    change (parent == t.cv.name) = true at mt
    change (parent == u.cv.name) = true at mu
    exact htu ((beq_iff_eq.mp mt).symm.trans (beq_iff_eq.mp mu))

private theorem ctor_groups_subset (types ctors : List ConstantInfo) :
    ((formers types).flatMap (ctorMembers ctors)).map Member.record ⊆ ctors := by
  rw [List.map_flatMap]
  intro c hc
  obtain ⟨t, _, hm⟩ := List.mem_flatMap.mp hc
  rw [map_ctor_record] at hm
  exact List.mem_of_mem_filter hm

private theorem extra_name_injective (first : ConstantInfo) :
    Function.Injective (extraName first) := by
  intro i j h
  have suff := (Name.str.inj h).2
  have digits := (String.append_right_inj "rec_").mp suff
  exact Nat.succ.inj (Nat.repr_injective digits)

private theorem original_name_ne_extra (t : Member) (first : ConstantInfo) (j : Nat) :
    originalName t ≠ extraName first j := by
  intro h
  have suff : "rec" = "rec_" ++ toString (j + 1) := (Name.str.inj h).2
  have size := congrArg String.length suff
  rw [String.length_append] at size
  change 3 = 4 + (toString (j + 1)).length at size
  omega

private theorem rec_records_spec {types recs : List ConstantInfo} {first : ConstantInfo}
    {originals extra : List Member}
    (ht : (types.map ConstantInfo.name).Nodup) (hle : types.length ≤ recs.length)
    (ho : (formers types).mapM (fun t => rawRecursor recs t.i (originalName t)) =
      some originals)
    (he : (List.range (recs.length - types.length)).mapM
        (fun j => rawRecursor recs (types.length + j) (extraName first j)) = some extra) :
    let rs := (originals ++ extra).map Member.record
    rs.Nodup ∧ rs ⊆ recs ∧ rs.length = recs.length := by
  have no := eq_map_of_mapM ho (fun _ _ h => (rawRecursor_spec h).2.1)
  have ne := eq_map_of_mapM he (fun _ _ h => (rawRecursor_spec h).2.1)
  have no' : ((formers types).map originalName).Nodup := by
    change ((formers types).map ((fun n : Name => n.str "rec") ∘
      (fun t => t.cv.name))).Nodup
    rw [← List.map_map, ← map_member_names, map_former_record]
    exact ht.map (fun _ _ h => (Name.str.inj h).1)
  have ne' : ((List.range (recs.length - types.length)).map (extraName first)).Nodup :=
    List.nodup_range.map (extra_name_injective first)
  have nodup : (((originals ++ extra).map Member.record).map ConstantInfo.name).Nodup := by
    rw [map_member_names, List.map_append, no, ne]
    refine List.nodup_append.mpr ⟨no', ne', ?_⟩
    intro a ha b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact original_name_ne_extra t first j
  refine ⟨List.Nodup.of_map _ nodup, ?_, ?_⟩
  · intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨t, _, run⟩ := mem_of_mapM ho hm
      exact (rawRecursor_spec run).1
    · obtain ⟨j, _, run⟩ := mem_of_mapM he hm
      exact (rawRecursor_spec run).1
  · have ol := congrArg List.length no
    have el := congrArg List.length ne
    simp [formers] at ol
    simp at el
    simp only [List.length_map, List.length_append]
    omega

private theorem perm_of_nodup_subset_length {xs ys : List ConstantInfo}
    (hn : xs.Nodup) (hs : xs ⊆ ys) (hl : xs.length = ys.length) :
    xs.Perm ys := by
  obtain ⟨zs, hp, hz⟩ := List.subperm_of_subset hn hs
  rw [← hz.eq_of_length (hp.length_eq.trans hl)]
  exact hp.symm

/-- A successful block parse preserves every submitted record exactly once. -/
theorem inspectBlock_members_records_perm {records : List ConstantInfo} {params : Nat}
    {b : BlockShape} (run : inspectBlock records params = some b) :
    ((BlockShape.members b).map Member.record).Perm records := by
  obtain ⟨hn, hsize, hle, hf, hc, hcount, first, originals, extra, _, ho, he, hr⟩ :=
    inspect_eq run
  let types := typeRecords records
  let ctors := ctorRecords records
  have ht : (types.map ConstantInfo.name).Nodup := names_filter_nodup hn
  have tc : ctors.Nodup := (List.Nodup.of_map _ hn).sublist List.filter_sublist
  have formers_eq : b.formers.map Member.record = types := by rw [hf, map_former_record]
  have ctor_eq : b.constructors.flatten.map Member.record =
      ((formers types).flatMap (ctorMembers ctors)).map Member.record := by rw [hc]; rfl
  have cn : (b.constructors.flatten.map Member.record).Nodup :=
    ctor_eq ▸ ctor_groups_nodup ht tc
  have csub : b.constructors.flatten.map Member.record ⊆ ctors :=
    ctor_eq ▸ ctor_groups_subset types ctors
  have ⟨rn, rsub, rlen⟩ := rec_records_spec (first := first) ht hle ho he
  change ((b.formers ++ b.constructors.flatten ++ b.recursors).map Member.record).Perm records
  rw [List.map_append, List.map_append, formers_eq, hr]
  apply perm_of_nodup_subset_length
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨List.Nodup.of_map _ ht, cn, ?_⟩, rn, ?_⟩
    · intro r htype c hctor eq
      subst c
      have hc' := csub hctor
      cases r <;> simp [types, ctors, typeRecords, ctorRecords] at htype hc'
    · intro r hformerOrCtor c hrec eq
      subst c
      have hr' := rsub hrec
      rcases List.mem_append.mp hformerOrCtor with htype | hctor
      · cases r <;> simp [types, typeRecords, recRecords] at htype hr'
      · have hc' := csub hctor
        cases r <;> simp [ctors, ctorRecords, recRecords] at hc' hr'
  · intro r hm
    simp only [List.mem_append] at hm
    rcases hm with (htype | hctor) | hrec
    · exact List.mem_of_mem_filter htype
    · exact List.mem_of_mem_filter (csub hctor)
    · exact List.mem_of_mem_filter (rsub hrec)
  · simpa only [List.length_append, List.length_map, hcount, rlen] using hsize.symm

/-- Names of the members of a successful block parse are distinct. -/
theorem inspectBlock_members_names_nodup {records : List ConstantInfo} {params : Nat}
    {b : BlockShape} (run : inspectBlock records params = some b) :
    ((BlockShape.members b).map (fun m => m.cv.name)).Nodup := by
  have hp := (inspectBlock_members_records_perm run).map ConstantInfo.name
  rw [← map_member_names]
  exact hp.nodup_iff.mpr (inspect_eq run).1

end VLean.EndToEnd.Encoder
