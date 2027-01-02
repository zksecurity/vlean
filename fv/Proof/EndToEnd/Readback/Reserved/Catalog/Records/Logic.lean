import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Family

/-! The catalog records of the propositions `Nat.le`, `Or`, `And`, `False`, `HEq`, `True`, `ByteArray.IsValidUTF8`
and the class `Decidable`.
Every row of the table is compared with the generated setup steps, and every
decoded type with the reference record. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Core.Admission
open Pins (Table checkTable)
open private flat from Proof.EndToEnd.Readback.Pins.Trace

def logicTable : Table := [
  (460, [1]),
  (499, [2, 460]),
  (500, [5, 499]),
  (505, [38]),
  (526, [45]),
  (528, [6, 526, 505]),
  (544, [50]),
  (545, [5, 544]),
  (548, [51]),
  (555, [53]),
  (559, [54]),
  (565, [56]),
  (594, [58, 544]),
  (614, [15, 613]),
  (618, [60, 613]),
  (731, [6, 526, 594]),
  (740, [7, 731, 565]),
  (838, [15, 837]),
  (897, [58, 460]),
  (913, [6, 614, 505]),
  (937, [5, 460]),
  (1020, [9, 913, 937]),
  (1021, [9, 913, 1020]),
  (1047, [6, 618, 505]),
  (1049, [7, 1047, 565]),
  (1055, [93, 1054]),
  (1059, [107, 1025, 1021]),
  (1060, [41, 1059]),
  (1065, [7, 528, 548]),
  (1067, [7, 1065, 548]),
  (1068, [9, 913, 1067]),
  (1069, [108, 1029, 1068]),
  (1070, [43, 1069]),
  (1074, [7, 528, 565]),
  (1076, [7, 1074, 548]),
  (1078, [7, 528, 555]),
  (1080, [7, 1078, 1049]),
  (1081, [9, 1076, 1080]),
  (1082, [9, 913, 1081]),
  (1083, [9, 913, 1082]),
  (1084, [109, 1038, 1083]),
  (1085, [46, 1084]),
  (1099, [7, 528, 559]),
  (1166, [48, 1165]),
  (1167, [40, 1060, 1070, 1085, 1166]),
  (1168, [18, 1055, 1167]),
  (1169, [15, 1168]),
  (1997, [58, 499]),
  (2592, [15, 2591]),
  (2594, [6, 2592, 505]),
  (2600, [9, 2594, 937]),
  (2605, [6, 838, 897]),
  (2677, [9, 937, 937]),
  (2678, [9, 937, 2677]),
  (2695, [181, 2694]),
  (2699, [185, 2674, 2678]),
  (2700, [41, 2699]),
  (2704, [7, 1078, 565]),
  (2705, [9, 565, 2704]),
  (2706, [9, 937, 2705]),
  (2707, [9, 937, 2706]),
  (2708, [186, 2681, 2707]),
  (2709, [43, 2708]),
  (2712, [9, 548, 2704]),
  (2713, [9, 937, 2712]),
  (2714, [9, 937, 2713]),
  (2715, [186, 2689, 2714]),
  (2716, [46, 2715]),
  (2765, [48, 2764]),
  (2766, [40, 2700, 2709, 2716, 2765]),
  (2767, [18, 2695, 2766]),
  (2768, [15, 2767]),
  (2794, [181, 2793]),
  (2798, [190, 2781, 2678]),
  (2799, [41, 2798]),
  (2803, [7, 1099, 555]),
  (2804, [9, 565, 2803]),
  (2805, [9, 565, 2804]),
  (2806, [9, 937, 2805]),
  (2807, [9, 937, 2806]),
  (2808, [191, 2784, 2807]),
  (2809, [43, 2808]),
  (2842, [48, 2841]),
  (2843, [86, 2799, 2809, 2842]),
  (2844, [18, 2794, 2843]),
  (2845, [15, 2844]),
  (2997, [15, 2996]),
  (2999, [6, 2997, 505]),
  (3000, [7, 2605, 2999]),
  (3026, [7, 740, 548]),
  (3072, [15, 3071]),
  (3074, [6, 3072, 1997]),
  (3076, [7, 3074, 2594]),
  (3078, [7, 3076, 565]),
  (4383, [9, 937, 500]),
  (4387, [15, 668]),
  (4389, [6, 4387, 505]),
  (4497, [35, 4496]),
  (4502, [236, 4494, 937]),
  (4503, [41, 4502]),
  (4511, [48, 4510]),
  (4512, [235, 4503, 4511]),
  (4513, [18, 4497, 4512]),
  (4514, [15, 4513]),
  (4531, [101, 4393, 4395, 4530]),
  (4533, [6, 4531, 505]),
  (4535, [7, 4533, 548]),
  (4537, [7, 4535, 565]),
  (4543, [93, 4542]),
  (4546, [111, 4381, 4383]),
  (4547, [41, 4546]),
  (4550, [9, 4537, 1078]),
  (4551, [9, 4389, 4550]),
  (4552, [9, 937, 4551]),
  (4553, [109, 4385, 4552]),
  (4554, [43, 4553]),
  (4577, [48, 4576]),
  (4578, [86, 4547, 4554, 4577]),
  (4579, [18, 4543, 4578]),
  (4580, [15, 4579]),
  (4779, [59, 4579]),
  (5444, [59, 1168]),
  (5457, [60, 1168]),
  (5532, [9, 548, 937]),
  (5533, [9, 545, 5532]),
  (5534, [9, 548, 5533]),
  (5535, [9, 545, 5534]),
  (5545, [156, 5544]),
  (5549, [267, 5530, 5535]),
  (5550, [41, 5549]),
  (5553, [7, 3026, 565]),
  (5555, [7, 5553, 548]),
  (5556, [9, 548, 5555]),
  (5557, [9, 545, 5556]),
  (5558, [202, 5537, 5557]),
  (5559, [43, 5558]),
  (5607, [48, 5606]),
  (5608, [86, 5550, 5559, 5607]),
  (5609, [18, 5545, 5608]),
  (5610, [15, 5609]),
  (5687, [35, 5686]),
  (5690, [171, 5681, 937]),
  (5691, [41, 5690]),
  (5694, [44, 5684, 528]),
  (5695, [43, 5694]),
  (5707, [48, 5706]),
  (5708, [86, 5691, 5695, 5707]),
  (5709, [18, 5687, 5708]),
  (5710, [15, 5709]),
  (5908, [59, 5609]),
  (6935, [101, 3082, 3084, 6934]),
  (6937, [6, 6935, 505]),
  (6939, [7, 6937, 548]),
  (6940, [7, 3078, 6939]),
  (6946, [93, 6945]),
  (6949, [111, 2598, 2600]),
  (6950, [41, 6949]),
  (6953, [9, 6940, 1078]),
  (6954, [9, 3000, 6953]),
  (6955, [9, 2594, 6954]),
  (6956, [109, 2603, 6955]),
  (6957, [43, 6956]),
  (6988, [48, 6987]),
  (6989, [86, 6950, 6957, 6988]),
  (6990, [18, 6946, 6989]),
  (6991, [15, 6990])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem logicTable_checked : checkTable logicTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def natLeItems : List Listed :=
  [⟨(0, 0, 0), 1059, 1060⟩, ⟨(1, 0, 0), 1069, 1070⟩, ⟨(1, 0, 1), 1084, 1085⟩, ⟨(2, 0, 0), 1165, 1166⟩]

theorem natLe_family : Family logicTable 1168
    ((Reserved.generatedFamilies.lookup (.str (.str .anonymous "Nat") "le")).get rfl) := by
  refine ⟨⟨1055, 1054, 1169, natLeItems, ⟨(0, 0, 0), 1059, 1060⟩, 0, 1, 1, 2, 1, 1025, 1021,
    ⟨⟨1167, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [natLeItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [natLeItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1069, 1070⟩, #v[69, 0, 1, 0, 0, 0, 0, 0], 1029, 1068, .inl ⟨5444, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [natLeItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | 1, found =>
      cases found
      exact ⟨⟨(1, 0, 1), 1084, 1085⟩, #v[69, 0, 1, 2, 0, 0, 0, 0], 1038, 1083, .inl ⟨5457, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [natLeItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 2, found => cases found

def orItems : List Listed :=
  [⟨(0, 0, 0), 2699, 2700⟩, ⟨(1, 0, 0), 2708, 2709⟩, ⟨(1, 0, 1), 2715, 2716⟩, ⟨(2, 0, 0), 2764, 2765⟩]

theorem or_family : Family logicTable 2767
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Or")).get rfl) := by
  refine ⟨⟨2695, 2694, 2768, orItems, ⟨(0, 0, 0), 2699, 2700⟩, 0, 2, 0, 2, 0, 2674, 2678,
    ⟨⟨2766, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [orItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [orItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2708, 2709⟩, #v[69, 0, 2, 1, 0, 0, 0, 0], 2681, 2707, .inr (by decide), rfl,
        ⟨by simp [orItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | 1, found =>
      cases found
      exact ⟨⟨(1, 0, 1), 2715, 2716⟩, #v[69, 0, 2, 1, 0, 0, 0, 0], 2689, 2714, .inr (by decide), rfl,
        ⟨by simp [orItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 2, found => cases found

def andItems : List Listed :=
  [⟨(0, 0, 0), 2798, 2799⟩, ⟨(1, 0, 0), 2808, 2809⟩, ⟨(2, 0, 0), 2841, 2842⟩]

theorem and_family : Family logicTable 2844
    ((Reserved.generatedFamilies.lookup (.str .anonymous "And")).get rfl) := by
  refine ⟨⟨2794, 2793, 2845, andItems, ⟨(0, 0, 0), 2798, 2799⟩, 0, 2, 0, 1, 0, 2781, 2678,
    ⟨⟨2843, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [andItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [andItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2808, 2809⟩, #v[69, 0, 2, 2, 0, 0, 0, 0], 2784, 2807, .inr (by decide), rfl,
        ⟨by simp [andItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def falseItems : List Listed :=
  [⟨(0, 0, 0), 4502, 4503⟩, ⟨(2, 0, 0), 4510, 4511⟩]

theorem false_family : Family logicTable 4513
    ((Reserved.generatedFamilies.lookup (.str .anonymous "False")).get rfl) := by
  refine ⟨⟨4497, 4496, 4514, falseItems, ⟨(0, 0, 0), 4502, 4503⟩, 0, 0, 0, 0, 0, 4494, 937,
    ⟨⟨4512, 2, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [falseItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [falseItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro _ _ found
    cases found

def decidableItems : List Listed :=
  [⟨(0, 0, 0), 4546, 4547⟩, ⟨(1, 0, 0), 4553, 4554⟩, ⟨(2, 0, 0), 4576, 4577⟩]

theorem decidable_family : Family logicTable 4579
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Decidable")).get rfl) := by
  refine ⟨⟨4543, 4542, 4580, decidableItems, ⟨(0, 0, 0), 4546, 4547⟩, 0, 1, 0, 1, 0, 4381, 4383,
    ⟨⟨4578, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [decidableItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [decidableItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 4553, 4554⟩, #v[69, 0, 1, 2, 0, 0, 0, 0], 4385, 4552, .inl ⟨4779, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [decidableItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hEqItems : List Listed :=
  [⟨(0, 0, 0), 5549, 5550⟩, ⟨(1, 0, 0), 5558, 5559⟩, ⟨(2, 0, 0), 5606, 5607⟩]

theorem hEq_family : Family logicTable 5609
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HEq")).get rfl) := by
  refine ⟨⟨5545, 5544, 5610, hEqItems, ⟨(0, 0, 0), 5549, 5550⟩, 1, 2, 2, 1, 0, 5530, 5535,
    ⟨⟨5608, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hEqItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hEqItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5558, 5559⟩, #v[69, 1, 2, 0, 0, 0, 0, 0], 5537, 5557, .inl ⟨5908, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hEqItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def trueItems : List Listed :=
  [⟨(0, 0, 0), 5690, 5691⟩, ⟨(1, 0, 0), 5694, 5695⟩, ⟨(2, 0, 0), 5706, 5707⟩]

theorem true_family : Family logicTable 5709
    ((Reserved.generatedFamilies.lookup (.str .anonymous "True")).get rfl) := by
  refine ⟨⟨5687, 5686, 5710, trueItems, ⟨(0, 0, 0), 5690, 5691⟩, 0, 0, 0, 1, 0, 5681, 937,
    ⟨⟨5708, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [trueItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [trueItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5694, 5695⟩, #v[69, 0, 0, 0, 0, 0, 0, 0], 5684, 528, .inr (by decide), rfl,
        ⟨by simp [trueItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def byteArrayIsValidUTF8Items : List Listed :=
  [⟨(0, 0, 0), 6949, 6950⟩, ⟨(1, 0, 0), 6956, 6957⟩, ⟨(2, 0, 0), 6987, 6988⟩]

theorem byteArrayIsValidUTF8_family : Family logicTable 6990
    ((Reserved.generatedFamilies.lookup (.str (.str .anonymous "ByteArray") "IsValidUTF8")).get rfl) := by
  refine ⟨⟨6946, 6945, 6991, byteArrayIsValidUTF8Items, ⟨(0, 0, 0), 6949, 6950⟩, 0, 1, 0, 1, 0, 2598, 2600,
    ⟨⟨6989, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [byteArrayIsValidUTF8Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [byteArrayIsValidUTF8Items, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6956, 6957⟩, #v[69, 0, 1, 2, 0, 0, 0, 0], 2603, 6955, .inr (by decide), rfl,
        ⟨by simp [byteArrayIsValidUTF8Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames.Catalog
