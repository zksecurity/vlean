import Proof.EndToEnd.Readback.Reserved.Records.Family
import Proof.EndToEnd.Readback.Reserved.Records.Table

/-! The descriptions of the six reserved families. The item lists and the
terms below repeat the setup graph, and every row is compared with it. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames
open Swirl K J0 Core.Admission CoreSoundness
open K.History (Assignment)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}

def natItems : List Listed :=
  [⟨(0, 0, 0), 519, 520⟩, ⟨(1, 0, 0), 528, 529⟩, ⟨(1, 0, 1), 536, 537⟩, ⟨(2, 0, 0), 609, 610⟩]

theorem nat_interfaces : Interfaces familyTable 612 513 natItems :=
  ⟨⟨611, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [natItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem nat_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 612).toList := by
  have name613 := labels 613 (.str .anonymous "Nat") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "Nat")).get rfl)
    (former := ⟨613, ⟨(0, 0, 0), 519, 520⟩, #v[68, 0, 0, 0, 2, 1, 0, 0], 494, 499⟩)
    (type := fun slot => .sort (.succ .zero))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    nat_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [natItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨615, ⟨(1, 0, 0), 528, 529⟩, #v[69, 0, 0, 0, 0, 0, 0, 0], 502, 527⟩,
      fun slot => .const (slot 613) [], rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [natItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name613]
  | 1, found =>
    cases found
    refine ⟨⟨617, ⟨(1, 0, 1), 536, 537⟩, #v[69, 0, 0, 1, 0, 0, 0, 0], 508, 535⟩,
      fun slot => .pi (.const (slot 613) []) (.const (slot 613) []), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [natItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name613]
  | _ + 2, found => cases found

def boolItems : List Listed :=
  [⟨(0, 0, 0), 634, 635⟩, ⟨(1, 0, 0), 638, 639⟩, ⟨(1, 0, 1), 642, 643⟩, ⟨(2, 0, 0), 664, 665⟩]

theorem bool_interfaces : Interfaces familyTable 667 630 boolItems :=
  ⟨⟨666, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [boolItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem bool_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 667).toList := by
  have name4386 := labels 4386 (.str .anonymous "Bool") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "Bool")).get rfl)
    (former := ⟨4386, ⟨(0, 0, 0), 634, 635⟩, #v[68, 0, 0, 0, 2, 0, 0, 0], 620, 499⟩)
    (type := fun slot => .sort (.succ .zero))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    bool_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [boolItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨669, ⟨(1, 0, 0), 638, 639⟩, #v[69, 0, 0, 0, 0, 0, 0, 0], 625, 527⟩,
      fun slot => .const (slot 4386) [], rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [boolItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name4386]
  | 1, found =>
    cases found
    refine ⟨⟨668, ⟨(1, 0, 1), 642, 643⟩, #v[69, 0, 0, 0, 0, 0, 0, 0], 621, 527⟩,
      fun slot => .const (slot 4386) [], rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [boolItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name4386]
  | _ + 2, found => cases found

def stringItems : List Listed :=
  [⟨(0, 0, 0), 7002, 7003⟩, ⟨(1, 0, 0), 7008, 7009⟩, ⟨(2, 0, 0), 7026, 7027⟩]

theorem string_interfaces : Interfaces familyTable 7029 6999 stringItems :=
  ⟨⟨7028, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [stringItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem string_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 7029).toList := by
  have name7030 := labels 7030 (.str .anonymous "String") (by decide)
  have name2591 := labels 2591 (.str .anonymous "ByteArray") (by decide)
  have name6990 := labels 6990 (.str (.str .anonymous "ByteArray") "IsValidUTF8") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "String")).get rfl)
    (former := ⟨7030, ⟨(0, 0, 0), 7002, 7003⟩, #v[68, 0, 0, 0, 1, 0, 0, 0], 671, 499⟩)
    (type := fun slot => .sort (.succ .zero))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    string_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [stringItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨7038, ⟨(1, 0, 0), 7008, 7009⟩, #v[69, 0, 0, 2, 0, 0, 0, 0], 677, 7007⟩,
      fun slot => .pi (.const (slot 2591) [])
        (.pi (.app (.const (slot 6990) []) (.bvar 0)) (.const (slot 7030) [])), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [stringItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name7030, name2591, name6990]
  | _ + 1, found => cases found

def charItems : List Listed :=
  [⟨(0, 0, 0), 2964, 2965⟩, ⟨(1, 0, 0), 2971, 2972⟩, ⟨(2, 0, 0), 2992, 2993⟩]

theorem char_interfaces : Interfaces familyTable 2995 2961 charItems :=
  ⟨⟨2994, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [charItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem char_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 2995).toList := by
  have name2996 := labels 2996 (.str .anonymous "Char") (by decide)
  have name2656 := labels 2656 (.str .anonymous "UInt32") (by decide)
  have name2952 := labels 2952 (.str (.str .anonymous "UInt32") "isValidChar") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "Char")).get rfl)
    (former := ⟨2996, ⟨(0, 0, 0), 2964, 2965⟩, #v[68, 0, 0, 0, 1, 0, 0, 0], 2607, 499⟩)
    (type := fun slot => .sort (.succ .zero))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    char_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [charItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨7242, ⟨(1, 0, 0), 2971, 2972⟩, #v[69, 0, 0, 2, 0, 0, 0, 0], 2610, 2970⟩,
      fun slot => .pi (.const (slot 2656) [])
        (.pi (.app (.const (slot 2952) []) (.bvar 0)) (.const (slot 2996) [])), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [charItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name2996, name2656, name2952]
  | _ + 1, found => cases found

def listItems : List Listed :=
  [⟨(0, 0, 0), 725, 726⟩, ⟨(1, 0, 0), 734, 735⟩, ⟨(1, 0, 1), 745, 746⟩, ⟨(2, 0, 0), 833, 834⟩]

theorem list_interfaces : Interfaces familyTable 836 721 listItems :=
  ⟨⟨835, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [listItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem list_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 836).toList := by
  have name837 := labels 837 (.str .anonymous "List") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "List")).get rfl)
    (former := ⟨837, ⟨(0, 0, 0), 725, 726⟩, #v[68, 1, 1, 0, 2, 1, 0, 0], 699, 694⟩)
    (type := fun slot => .pi (.sort (.succ (.param 0))) (.sort (.succ (.param 0))))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    list_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [listItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨3203, ⟨(1, 0, 0), 734, 735⟩, #v[69, 1, 1, 0, 0, 0, 0, 0], 703, 733⟩,
      fun slot => .pi (.sort (.succ (.param 0))) (.app (.const (slot 837) [.param 0]) (.bvar 0)), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [listItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, level, List.map_cons, List.map_nil, Option.getD_some, name837]
    rfl
  | 1, found =>
    cases found
    refine ⟨⟨3237, ⟨(1, 0, 1), 745, 746⟩, #v[69, 1, 1, 2, 0, 0, 0, 0], 711, 744⟩,
      fun slot => .pi (.sort (.succ (.param 0))) (.pi (.bvar 0) (.pi
        (.app (.const (slot 837) [.param 0]) (.bvar 1)) (.app (.const (slot 837) [.param 0]) (.bvar 2)))), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [listItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, level, List.map_cons, List.map_nil, Option.getD_some, name837]
    rfl
  | _ + 2, found => cases found

def eqItems : List Listed :=
  [⟨(0, 0, 0), 3019, 3020⟩, ⟨(1, 0, 0), 3030, 3031⟩, ⟨(2, 0, 0), 3067, 3068⟩]

theorem eq_interfaces : Interfaces familyTable 3070 3015 eqItems :=
  ⟨⟨3069, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [eqItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem eq_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 3070).toList := by
  have name3071 := labels 3071 (.str .anonymous "Eq") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "Eq")).get rfl)
    (former := ⟨3071, ⟨(0, 0, 0), 3019, 3020⟩, #v[68, 1, 2, 1, 1, 0, 0, 0], 3002, 3004⟩)
    (type := fun slot => .pi (.sort (.param 0)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    eq_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [eqItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨5252, ⟨(1, 0, 0), 3030, 3031⟩, #v[69, 1, 2, 0, 0, 0, 0, 0], 3006, 3029⟩,
      fun slot => .pi (.sort (.param 0)) (.pi (.bvar 0)
        (.app (.app (.app (.const (slot 3071) [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0))), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [eqItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, level, List.map_cons, List.map_nil, Option.getD_some, name3071]
    rfl
  | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames
