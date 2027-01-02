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
  [⟨(0, 0, 0), 520, 521⟩, ⟨(1, 0, 0), 529, 530⟩, ⟨(1, 0, 1), 537, 538⟩, ⟨(2, 0, 0), 610, 611⟩]

theorem nat_interfaces : Interfaces familyTable 613 514 natItems :=
  ⟨⟨612, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [natItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem nat_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 613).toList := by
  have name614 := labels 614 (.str .anonymous "Nat") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "Nat")).get rfl)
    (former := ⟨614, ⟨(0, 0, 0), 520, 521⟩, #v[68, 0, 0, 0, 2, 1, 0, 0], 495, 500⟩)
    (type := fun slot => .sort (.succ .zero))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    nat_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [natItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨616, ⟨(1, 0, 0), 529, 530⟩, #v[69, 0, 0, 0, 0, 0, 0, 0], 503, 528⟩,
      fun slot => .const (slot 614) [], rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [natItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name614]
  | 1, found =>
    cases found
    refine ⟨⟨618, ⟨(1, 0, 1), 537, 538⟩, #v[69, 0, 0, 1, 0, 0, 0, 0], 509, 536⟩,
      fun slot => .pi (.const (slot 614) []) (.const (slot 614) []), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [natItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name614]
  | _ + 2, found => cases found

def boolItems : List Listed :=
  [⟨(0, 0, 0), 635, 636⟩, ⟨(1, 0, 0), 639, 640⟩, ⟨(1, 0, 1), 643, 644⟩, ⟨(2, 0, 0), 665, 666⟩]

theorem bool_interfaces : Interfaces familyTable 668 631 boolItems :=
  ⟨⟨667, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [boolItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem bool_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 668).toList := by
  have name4387 := labels 4387 (.str .anonymous "Bool") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "Bool")).get rfl)
    (former := ⟨4387, ⟨(0, 0, 0), 635, 636⟩, #v[68, 0, 0, 0, 2, 0, 0, 0], 621, 500⟩)
    (type := fun slot => .sort (.succ .zero))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    bool_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [boolItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨670, ⟨(1, 0, 0), 639, 640⟩, #v[69, 0, 0, 0, 0, 0, 0, 0], 626, 528⟩,
      fun slot => .const (slot 4387) [], rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [boolItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name4387]
  | 1, found =>
    cases found
    refine ⟨⟨669, ⟨(1, 0, 1), 643, 644⟩, #v[69, 0, 0, 0, 0, 0, 0, 0], 622, 528⟩,
      fun slot => .const (slot 4387) [], rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [boolItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name4387]
  | _ + 2, found => cases found

def stringItems : List Listed :=
  [⟨(0, 0, 0), 7003, 7004⟩, ⟨(1, 0, 0), 7009, 7010⟩, ⟨(2, 0, 0), 7027, 7028⟩]

theorem string_interfaces : Interfaces familyTable 7030 7000 stringItems :=
  ⟨⟨7029, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [stringItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem string_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 7030).toList := by
  have name7031 := labels 7031 (.str .anonymous "String") (by decide)
  have name2592 := labels 2592 (.str .anonymous "ByteArray") (by decide)
  have name6991 := labels 6991 (.str (.str .anonymous "ByteArray") "IsValidUTF8") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "String")).get rfl)
    (former := ⟨7031, ⟨(0, 0, 0), 7003, 7004⟩, #v[68, 0, 0, 0, 1, 0, 0, 0], 672, 500⟩)
    (type := fun slot => .sort (.succ .zero))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    string_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [stringItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨7039, ⟨(1, 0, 0), 7009, 7010⟩, #v[69, 0, 0, 2, 0, 0, 0, 0], 678, 7008⟩,
      fun slot => .pi (.const (slot 2592) [])
        (.pi (.app (.const (slot 6991) []) (.bvar 0)) (.const (slot 7031) [])), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [stringItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name7031, name2592, name6991]
  | _ + 1, found => cases found

def charItems : List Listed :=
  [⟨(0, 0, 0), 2965, 2966⟩, ⟨(1, 0, 0), 2972, 2973⟩, ⟨(2, 0, 0), 2993, 2994⟩]

theorem char_interfaces : Interfaces familyTable 2996 2962 charItems :=
  ⟨⟨2995, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [charItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem char_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 2996).toList := by
  have name2997 := labels 2997 (.str .anonymous "Char") (by decide)
  have name2657 := labels 2657 (.str .anonymous "UInt32") (by decide)
  have name2953 := labels 2953 (.str (.str .anonymous "UInt32") "isValidChar") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "Char")).get rfl)
    (former := ⟨2997, ⟨(0, 0, 0), 2965, 2966⟩, #v[68, 0, 0, 0, 1, 0, 0, 0], 2608, 500⟩)
    (type := fun slot => .sort (.succ .zero))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    char_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [charItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨7243, ⟨(1, 0, 0), 2972, 2973⟩, #v[69, 0, 0, 2, 0, 0, 0, 0], 2611, 2971⟩,
      fun slot => .pi (.const (slot 2657) [])
        (.pi (.app (.const (slot 2953) []) (.bvar 0)) (.const (slot 2997) [])), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [charItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, List.map_nil, Option.getD_some, name2997, name2657, name2953]
  | _ + 1, found => cases found

def listItems : List Listed :=
  [⟨(0, 0, 0), 726, 727⟩, ⟨(1, 0, 0), 735, 736⟩, ⟨(1, 0, 1), 746, 747⟩, ⟨(2, 0, 0), 834, 835⟩]

theorem list_interfaces : Interfaces familyTable 837 722 listItems :=
  ⟨⟨836, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [listItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem list_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 837).toList := by
  have name838 := labels 838 (.str .anonymous "List") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "List")).get rfl)
    (former := ⟨838, ⟨(0, 0, 0), 726, 727⟩, #v[68, 1, 1, 0, 2, 1, 0, 0], 700, 695⟩)
    (type := fun slot => .pi (.sort (.succ (.param 0))) (.sort (.succ (.param 0))))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    list_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [listItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨3204, ⟨(1, 0, 0), 735, 736⟩, #v[69, 1, 1, 0, 0, 0, 0, 0], 704, 734⟩,
      fun slot => .pi (.sort (.succ (.param 0))) (.app (.const (slot 838) [.param 0]) (.bvar 0)), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [listItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, level, List.map_cons, List.map_nil, Option.getD_some, name838]
    rfl
  | 1, found =>
    cases found
    refine ⟨⟨3238, ⟨(1, 0, 1), 746, 747⟩, #v[69, 1, 1, 2, 0, 0, 0, 0], 712, 745⟩,
      fun slot => .pi (.sort (.succ (.param 0))) (.pi (.bvar 0) (.pi
        (.app (.const (slot 838) [.param 0]) (.bvar 1)) (.app (.const (slot 838) [.param 0]) (.bvar 2)))), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [listItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, level, List.map_cons, List.map_nil, Option.getD_some, name838]
    rfl
  | _ + 2, found => cases found

def eqItems : List Listed :=
  [⟨(0, 0, 0), 3020, 3021⟩, ⟨(1, 0, 0), 3031, 3032⟩, ⟨(2, 0, 0), 3068, 3069⟩]

theorem eq_interfaces : Interfaces familyTable 3071 3016 eqItems :=
  ⟨⟨3070, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, by
    simp only [eqItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩, by decide⟩

theorem eq_described (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) : described log ids (arena 3071).toList := by
  have name3072 := labels 3072 (.str .anonymous "Eq") (by decide)
  refine describe (id := (Reserved.familyRecord (.str .anonymous "Eq")).get rfl)
    (former := ⟨3072, ⟨(0, 0, 0), 3020, 3021⟩, #v[68, 1, 2, 1, 1, 0, 0, 0], 3003, 3005⟩)
    (type := fun slot => .pi (.sort (.param 0)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))))
    replay good (.of_check replay familyTable_checked) (.of_check replay good familyTable_checked) labels
    eq_interfaces ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    ⟨⟨_, rfl, rfl⟩, by simp [eqItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩ rfl ?_
  intro j c found
  match j, found with
  | 0, found =>
    cases found
    refine ⟨⟨5253, ⟨(1, 0, 0), 3031, 3032⟩, #v[69, 1, 2, 0, 0, 0, 0, 0], 3007, 3030⟩,
      fun slot => .pi (.sort (.param 0)) (.pi (.bvar 0)
        (.app (.app (.app (.const (slot 3072) [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0))), rfl,
      ⟨⟨_, rfl, rfl⟩, by simp [eqItems], ⟨_, rfl, rfl⟩, by decide, fun _ => ⟨7, rfl⟩⟩, ?_⟩
    simp only [Reserved.namedTerm, term, level, List.map_cons, List.map_nil, Option.getD_some, name3072]
    rfl
  | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames
