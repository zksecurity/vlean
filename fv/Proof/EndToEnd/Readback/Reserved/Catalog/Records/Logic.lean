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
  (459, [1]),
  (498, [2, 459]),
  (499, [5, 498]),
  (504, [38]),
  (525, [45]),
  (527, [6, 525, 504]),
  (543, [50]),
  (544, [5, 543]),
  (547, [51]),
  (554, [53]),
  (558, [54]),
  (564, [56]),
  (593, [58, 543]),
  (613, [15, 612]),
  (617, [60, 612]),
  (730, [6, 525, 593]),
  (739, [7, 730, 564]),
  (837, [15, 836]),
  (896, [58, 459]),
  (912, [6, 613, 504]),
  (936, [5, 459]),
  (1019, [9, 912, 936]),
  (1020, [9, 912, 1019]),
  (1046, [6, 617, 504]),
  (1048, [7, 1046, 564]),
  (1054, [93, 1053]),
  (1058, [107, 1024, 1020]),
  (1059, [41, 1058]),
  (1064, [7, 527, 547]),
  (1066, [7, 1064, 547]),
  (1067, [9, 912, 1066]),
  (1068, [108, 1028, 1067]),
  (1069, [43, 1068]),
  (1073, [7, 527, 564]),
  (1075, [7, 1073, 547]),
  (1077, [7, 527, 554]),
  (1079, [7, 1077, 1048]),
  (1080, [9, 1075, 1079]),
  (1081, [9, 912, 1080]),
  (1082, [9, 912, 1081]),
  (1083, [109, 1037, 1082]),
  (1084, [46, 1083]),
  (1098, [7, 527, 558]),
  (1165, [48, 1164]),
  (1166, [40, 1059, 1069, 1084, 1165]),
  (1167, [18, 1054, 1166]),
  (1168, [15, 1167]),
  (1996, [58, 498]),
  (2591, [15, 2590]),
  (2593, [6, 2591, 504]),
  (2599, [9, 2593, 936]),
  (2604, [6, 837, 896]),
  (2676, [9, 936, 936]),
  (2677, [9, 936, 2676]),
  (2694, [180, 2693]),
  (2698, [184, 2673, 2677]),
  (2699, [41, 2698]),
  (2703, [7, 1077, 564]),
  (2704, [9, 564, 2703]),
  (2705, [9, 936, 2704]),
  (2706, [9, 936, 2705]),
  (2707, [185, 2680, 2706]),
  (2708, [43, 2707]),
  (2711, [9, 547, 2703]),
  (2712, [9, 936, 2711]),
  (2713, [9, 936, 2712]),
  (2714, [185, 2688, 2713]),
  (2715, [46, 2714]),
  (2764, [48, 2763]),
  (2765, [40, 2699, 2708, 2715, 2764]),
  (2766, [18, 2694, 2765]),
  (2767, [15, 2766]),
  (2793, [180, 2792]),
  (2797, [189, 2780, 2677]),
  (2798, [41, 2797]),
  (2802, [7, 1098, 554]),
  (2803, [9, 564, 2802]),
  (2804, [9, 564, 2803]),
  (2805, [9, 936, 2804]),
  (2806, [9, 936, 2805]),
  (2807, [190, 2783, 2806]),
  (2808, [43, 2807]),
  (2841, [48, 2840]),
  (2842, [86, 2798, 2808, 2841]),
  (2843, [18, 2793, 2842]),
  (2844, [15, 2843]),
  (2996, [15, 2995]),
  (2998, [6, 2996, 504]),
  (2999, [7, 2604, 2998]),
  (3025, [7, 739, 547]),
  (3071, [15, 3070]),
  (3073, [6, 3071, 1996]),
  (3075, [7, 3073, 2593]),
  (3077, [7, 3075, 564]),
  (4382, [9, 936, 499]),
  (4386, [15, 667]),
  (4388, [6, 4386, 504]),
  (4496, [35, 4495]),
  (4501, [235, 4493, 936]),
  (4502, [41, 4501]),
  (4510, [48, 4509]),
  (4511, [234, 4502, 4510]),
  (4512, [18, 4496, 4511]),
  (4513, [15, 4512]),
  (4530, [101, 4392, 4394, 4529]),
  (4532, [6, 4530, 504]),
  (4534, [7, 4532, 547]),
  (4536, [7, 4534, 564]),
  (4542, [93, 4541]),
  (4545, [111, 4380, 4382]),
  (4546, [41, 4545]),
  (4549, [9, 4536, 1077]),
  (4550, [9, 4388, 4549]),
  (4551, [9, 936, 4550]),
  (4552, [109, 4384, 4551]),
  (4553, [43, 4552]),
  (4576, [48, 4575]),
  (4577, [86, 4546, 4553, 4576]),
  (4578, [18, 4542, 4577]),
  (4579, [15, 4578]),
  (4778, [59, 4578]),
  (5443, [59, 1167]),
  (5456, [60, 1167]),
  (5531, [9, 547, 936]),
  (5532, [9, 544, 5531]),
  (5533, [9, 547, 5532]),
  (5534, [9, 544, 5533]),
  (5544, [155, 5543]),
  (5548, [266, 5529, 5534]),
  (5549, [41, 5548]),
  (5552, [7, 3025, 564]),
  (5554, [7, 5552, 547]),
  (5555, [9, 547, 5554]),
  (5556, [9, 544, 5555]),
  (5557, [201, 5536, 5556]),
  (5558, [43, 5557]),
  (5606, [48, 5605]),
  (5607, [86, 5549, 5558, 5606]),
  (5608, [18, 5544, 5607]),
  (5609, [15, 5608]),
  (5686, [35, 5685]),
  (5689, [170, 5680, 936]),
  (5690, [41, 5689]),
  (5693, [44, 5683, 527]),
  (5694, [43, 5693]),
  (5706, [48, 5705]),
  (5707, [86, 5690, 5694, 5706]),
  (5708, [18, 5686, 5707]),
  (5709, [15, 5708]),
  (5907, [59, 5608]),
  (6934, [101, 3081, 3083, 6933]),
  (6936, [6, 6934, 504]),
  (6938, [7, 6936, 547]),
  (6939, [7, 3077, 6938]),
  (6945, [93, 6944]),
  (6948, [111, 2597, 2599]),
  (6949, [41, 6948]),
  (6952, [9, 6939, 1077]),
  (6953, [9, 2999, 6952]),
  (6954, [9, 2593, 6953]),
  (6955, [109, 2602, 6954]),
  (6956, [43, 6955]),
  (6987, [48, 6986]),
  (6988, [86, 6949, 6956, 6987]),
  (6989, [18, 6945, 6988]),
  (6990, [15, 6989])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem logicTable_checked : checkTable logicTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def natLeItems : List Listed :=
  [⟨(0, 0, 0), 1058, 1059⟩, ⟨(1, 0, 0), 1068, 1069⟩, ⟨(1, 0, 1), 1083, 1084⟩, ⟨(2, 0, 0), 1164, 1165⟩]

theorem natLe_family : Family logicTable 1167
    ((Reserved.generatedFamilies.lookup (.str (.str .anonymous "Nat") "le")).get rfl) := by
  refine ⟨⟨1054, 1053, 1168, natLeItems, ⟨(0, 0, 0), 1058, 1059⟩, 0, 1, 1, 2, 1, 1024, 1020,
    ⟨⟨1166, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [natLeItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [natLeItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1068, 1069⟩, #v[69, 0, 1, 0, 0, 0, 0, 0], 1028, 1067, .inl ⟨5443, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [natLeItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | 1, found =>
      cases found
      exact ⟨⟨(1, 0, 1), 1083, 1084⟩, #v[69, 0, 1, 2, 0, 0, 0, 0], 1037, 1082, .inl ⟨5456, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [natLeItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 2, found => cases found

def orItems : List Listed :=
  [⟨(0, 0, 0), 2698, 2699⟩, ⟨(1, 0, 0), 2707, 2708⟩, ⟨(1, 0, 1), 2714, 2715⟩, ⟨(2, 0, 0), 2763, 2764⟩]

theorem or_family : Family logicTable 2766
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Or")).get rfl) := by
  refine ⟨⟨2694, 2693, 2767, orItems, ⟨(0, 0, 0), 2698, 2699⟩, 0, 2, 0, 2, 0, 2673, 2677,
    ⟨⟨2765, 4, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [orItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [orItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2707, 2708⟩, #v[69, 0, 2, 1, 0, 0, 0, 0], 2680, 2706, .inr (by decide), rfl,
        ⟨by simp [orItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | 1, found =>
      cases found
      exact ⟨⟨(1, 0, 1), 2714, 2715⟩, #v[69, 0, 2, 1, 0, 0, 0, 0], 2688, 2713, .inr (by decide), rfl,
        ⟨by simp [orItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 2, found => cases found

def andItems : List Listed :=
  [⟨(0, 0, 0), 2797, 2798⟩, ⟨(1, 0, 0), 2807, 2808⟩, ⟨(2, 0, 0), 2840, 2841⟩]

theorem and_family : Family logicTable 2843
    ((Reserved.generatedFamilies.lookup (.str .anonymous "And")).get rfl) := by
  refine ⟨⟨2793, 2792, 2844, andItems, ⟨(0, 0, 0), 2797, 2798⟩, 0, 2, 0, 1, 0, 2780, 2677,
    ⟨⟨2842, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [andItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [andItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2807, 2808⟩, #v[69, 0, 2, 2, 0, 0, 0, 0], 2783, 2806, .inr (by decide), rfl,
        ⟨by simp [andItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def falseItems : List Listed :=
  [⟨(0, 0, 0), 4501, 4502⟩, ⟨(2, 0, 0), 4509, 4510⟩]

theorem false_family : Family logicTable 4512
    ((Reserved.generatedFamilies.lookup (.str .anonymous "False")).get rfl) := by
  refine ⟨⟨4496, 4495, 4513, falseItems, ⟨(0, 0, 0), 4501, 4502⟩, 0, 0, 0, 0, 0, 4493, 936,
    ⟨⟨4511, 2, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [falseItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [falseItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro _ _ found
    cases found

def decidableItems : List Listed :=
  [⟨(0, 0, 0), 4545, 4546⟩, ⟨(1, 0, 0), 4552, 4553⟩, ⟨(2, 0, 0), 4575, 4576⟩]

theorem decidable_family : Family logicTable 4578
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Decidable")).get rfl) := by
  refine ⟨⟨4542, 4541, 4579, decidableItems, ⟨(0, 0, 0), 4545, 4546⟩, 0, 1, 0, 1, 0, 4380, 4382,
    ⟨⟨4577, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [decidableItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [decidableItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 4552, 4553⟩, #v[69, 0, 1, 2, 0, 0, 0, 0], 4384, 4551, .inl ⟨4778, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [decidableItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hEqItems : List Listed :=
  [⟨(0, 0, 0), 5548, 5549⟩, ⟨(1, 0, 0), 5557, 5558⟩, ⟨(2, 0, 0), 5605, 5606⟩]

theorem hEq_family : Family logicTable 5608
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HEq")).get rfl) := by
  refine ⟨⟨5544, 5543, 5609, hEqItems, ⟨(0, 0, 0), 5548, 5549⟩, 1, 2, 2, 1, 0, 5529, 5534,
    ⟨⟨5607, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hEqItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hEqItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5557, 5558⟩, #v[69, 1, 2, 0, 0, 0, 0, 0], 5536, 5556, .inl ⟨5907, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hEqItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def trueItems : List Listed :=
  [⟨(0, 0, 0), 5689, 5690⟩, ⟨(1, 0, 0), 5693, 5694⟩, ⟨(2, 0, 0), 5705, 5706⟩]

theorem true_family : Family logicTable 5708
    ((Reserved.generatedFamilies.lookup (.str .anonymous "True")).get rfl) := by
  refine ⟨⟨5686, 5685, 5709, trueItems, ⟨(0, 0, 0), 5689, 5690⟩, 0, 0, 0, 1, 0, 5680, 936,
    ⟨⟨5707, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [trueItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [trueItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5693, 5694⟩, #v[69, 0, 0, 0, 0, 0, 0, 0], 5683, 527, .inr (by decide), rfl,
        ⟨by simp [trueItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def byteArrayIsValidUTF8Items : List Listed :=
  [⟨(0, 0, 0), 6948, 6949⟩, ⟨(1, 0, 0), 6955, 6956⟩, ⟨(2, 0, 0), 6986, 6987⟩]

theorem byteArrayIsValidUTF8_family : Family logicTable 6989
    ((Reserved.generatedFamilies.lookup (.str (.str .anonymous "ByteArray") "IsValidUTF8")).get rfl) := by
  refine ⟨⟨6945, 6944, 6990, byteArrayIsValidUTF8Items, ⟨(0, 0, 0), 6948, 6949⟩, 0, 1, 0, 1, 0, 2597, 2599,
    ⟨⟨6988, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [byteArrayIsValidUTF8Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [byteArrayIsValidUTF8Items, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6955, 6956⟩, #v[69, 0, 1, 2, 0, 0, 0, 0], 2602, 6954, .inr (by decide), rfl,
        ⟨by simp [byteArrayIsValidUTF8Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames.Catalog
