import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Family

/-! The catalog records of the homogeneous operator classes, `OfNat`, `BEq`, `LT` and `LE`.
Every row of the table is compared with the generated setup steps, and every
decoded type with the reference record. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Core.Admission
open Pins (Table checkTable)
open private flat from Proof.EndToEnd.Readback.Pins.Trace

def homogeneousTable : Table := [
  (459, [1]),
  (504, [38]),
  (525, [45]),
  (543, [50]),
  (547, [51]),
  (554, [53]),
  (558, [54]),
  (564, [56]),
  (593, [58, 543]),
  (613, [15, 612]),
  (691, [2, 543]),
  (692, [5, 691]),
  (694, [9, 692, 692]),
  (730, [6, 525, 593]),
  (739, [7, 730, 564]),
  (741, [7, 730, 554]),
  (751, [81]),
  (752, [2, 751]),
  (753, [5, 752]),
  (813, [85, 543, 751]),
  (912, [6, 613, 504]),
  (936, [5, 459]),
  (937, [9, 564, 936]),
  (938, [9, 547, 937]),
  (943, [72, 942]),
  (946, [87, 928, 694]),
  (947, [41, 946]),
  (950, [9, 938, 739]),
  (951, [9, 692, 950]),
  (952, [88, 933, 951]),
  (953, [43, 952]),
  (977, [48, 976]),
  (978, [86, 947, 953, 977]),
  (979, [18, 943, 978]),
  (980, [15, 979]),
  (1011, [59, 979]),
  (1279, [3, 691, 752]),
  (1444, [5, 1279]),
  (1445, [9, 753, 1444]),
  (1446, [9, 692, 1445]),
  (1450, [9, 564, 558]),
  (1451, [9, 564, 1450]),
  (1462, [128, 1461]),
  (1466, [130, 1442, 1446]),
  (1467, [41, 1466]),
  (1471, [6, 525, 813]),
  (1473, [7, 1471, 554]),
  (1475, [7, 1473, 564]),
  (1476, [9, 1451, 1475]),
  (1477, [9, 753, 1476]),
  (1478, [9, 692, 1477]),
  (1479, [131, 1448, 1478]),
  (1480, [43, 1479]),
  (1530, [48, 1529]),
  (1531, [86, 1467, 1480, 1530]),
  (1532, [18, 1462, 1531]),
  (1533, [15, 1532]),
  (1616, [9, 912, 554]),
  (1617, [9, 547, 1616]),
  (1622, [72, 1621]),
  (1625, [87, 1611, 694]),
  (1626, [41, 1625]),
  (1629, [9, 1617, 739]),
  (1630, [9, 692, 1629]),
  (1631, [88, 1614, 1630]),
  (1632, [43, 1631]),
  (1655, [48, 1654]),
  (1656, [86, 1626, 1632, 1655]),
  (1657, [18, 1622, 1656]),
  (1658, [15, 1657]),
  (1674, [59, 1532]),
  (1722, [59, 1657]),
  (2038, [9, 912, 692]),
  (2039, [9, 692, 2038]),
  (2049, [155, 2048]),
  (2053, [156, 2033, 2039]),
  (2054, [41, 2053]),
  (2059, [7, 741, 564]),
  (2060, [9, 564, 2059]),
  (2061, [9, 912, 2060]),
  (2062, [9, 692, 2061]),
  (2063, [157, 2041, 2062]),
  (2064, [43, 2063]),
  (2101, [48, 2100]),
  (2102, [86, 2054, 2064, 2101]),
  (2103, [18, 2049, 2102]),
  (2104, [15, 2103]),
  (2142, [59, 2103]),
  (4386, [15, 667]),
  (4388, [6, 4386, 504]),
  (4701, [72, 4700]),
  (4704, [87, 4693, 694]),
  (4705, [41, 4704]),
  (4708, [88, 4698, 951]),
  (4709, [43, 4708]),
  (4715, [48, 4714]),
  (4716, [86, 4705, 4709, 4715]),
  (4717, [18, 4701, 4716]),
  (4718, [15, 4717]),
  (4746, [59, 4717]),
  (5060, [9, 564, 554]),
  (5061, [9, 547, 5060]),
  (5066, [72, 5065]),
  (5069, [87, 5055, 694]),
  (5070, [41, 5069]),
  (5073, [9, 5061, 739]),
  (5074, [9, 692, 5073]),
  (5075, [88, 5058, 5074]),
  (5076, [43, 5075]),
  (5097, [48, 5096]),
  (5098, [86, 5070, 5076, 5097]),
  (5099, [18, 5066, 5098]),
  (5100, [15, 5099]),
  (5169, [59, 5099]),
  (6036, [72, 6035]),
  (6039, [87, 6030, 694]),
  (6040, [41, 6039]),
  (6043, [88, 6033, 5074]),
  (6044, [43, 6043]),
  (6050, [48, 6049]),
  (6051, [86, 6040, 6044, 6050]),
  (6052, [18, 6036, 6051]),
  (6053, [15, 6052]),
  (6120, [59, 6052]),
  (6269, [72, 6268]),
  (6272, [87, 6263, 694]),
  (6273, [41, 6272]),
  (6276, [88, 6266, 5074]),
  (6277, [43, 6276]),
  (6283, [48, 6282]),
  (6284, [86, 6273, 6277, 6283]),
  (6285, [18, 6269, 6284]),
  (6286, [15, 6285]),
  (6352, [59, 6285]),
  (6644, [72, 6643]),
  (6647, [87, 6638, 694]),
  (6648, [41, 6647]),
  (6651, [88, 6641, 5074]),
  (6652, [43, 6651]),
  (6658, [48, 6657]),
  (6659, [86, 6648, 6652, 6658]),
  (6660, [18, 6644, 6659]),
  (6661, [15, 6660]),
  (6727, [59, 6660]),
  (8350, [9, 564, 4388]),
  (8351, [9, 547, 8350]),
  (8356, [72, 8355]),
  (8359, [87, 8345, 694]),
  (8360, [41, 8359]),
  (8363, [9, 8351, 739]),
  (8364, [9, 692, 8363]),
  (8365, [88, 8348, 8364]),
  (8366, [43, 8365]),
  (8389, [48, 8388]),
  (8390, [86, 8360, 8366, 8389]),
  (8391, [18, 8356, 8390]),
  (8392, [15, 8391]),
  (8446, [59, 8391]),
  (8569, [72, 8568]),
  (8572, [87, 8563, 694]),
  (8573, [41, 8572]),
  (8576, [88, 8566, 5074]),
  (8577, [43, 8576]),
  (8583, [48, 8582]),
  (8584, [86, 8573, 8577, 8583]),
  (8585, [18, 8569, 8584]),
  (8586, [15, 8585]),
  (8652, [59, 8585])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem homogeneousTable_checked : checkTable homogeneousTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def ltItems : List Listed :=
  [⟨(0, 0, 0), 946, 947⟩, ⟨(1, 0, 0), 952, 953⟩, ⟨(2, 0, 0), 976, 977⟩]

theorem lt_family : Family homogeneousTable 979
    ((Reserved.generatedFamilies.lookup (.str .anonymous "LT")).get rfl) := by
  refine ⟨⟨943, 942, 980, ltItems, ⟨(0, 0, 0), 946, 947⟩, 1, 1, 0, 1, 0, 928, 694,
    ⟨⟨978, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [ltItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [ltItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 952, 953⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 933, 951, .inl ⟨1011, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [ltItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def powItems : List Listed :=
  [⟨(0, 0, 0), 1466, 1467⟩, ⟨(1, 0, 0), 1479, 1480⟩, ⟨(2, 0, 0), 1529, 1530⟩]

theorem pow_family : Family homogeneousTable 1532
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Pow")).get rfl) := by
  refine ⟨⟨1462, 1461, 1533, powItems, ⟨(0, 0, 0), 1466, 1467⟩, 2, 2, 0, 1, 0, 1442, 1446,
    ⟨⟨1531, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [powItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [powItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1479, 1480⟩, #v[69, 2, 2, 1, 0, 0, 0, 0], 1448, 1478, .inl ⟨1674, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [powItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def natPowItems : List Listed :=
  [⟨(0, 0, 0), 1625, 1626⟩, ⟨(1, 0, 0), 1631, 1632⟩, ⟨(2, 0, 0), 1654, 1655⟩]

theorem natPow_family : Family homogeneousTable 1657
    ((Reserved.generatedFamilies.lookup (.str .anonymous "NatPow")).get rfl) := by
  refine ⟨⟨1622, 1621, 1658, natPowItems, ⟨(0, 0, 0), 1625, 1626⟩, 1, 1, 0, 1, 0, 1611, 694,
    ⟨⟨1656, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [natPowItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [natPowItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1631, 1632⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 1614, 1630, .inl ⟨1722, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [natPowItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def ofNatItems : List Listed :=
  [⟨(0, 0, 0), 2053, 2054⟩, ⟨(1, 0, 0), 2063, 2064⟩, ⟨(2, 0, 0), 2100, 2101⟩]

theorem ofNat_family : Family homogeneousTable 2103
    ((Reserved.generatedFamilies.lookup (.str .anonymous "OfNat")).get rfl) := by
  refine ⟨⟨2049, 2048, 2104, ofNatItems, ⟨(0, 0, 0), 2053, 2054⟩, 1, 2, 0, 1, 0, 2033, 2039,
    ⟨⟨2102, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [ofNatItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [ofNatItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2063, 2064⟩, #v[69, 1, 2, 1, 0, 0, 0, 0], 2041, 2062, .inl ⟨2142, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [ofNatItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def leItems : List Listed :=
  [⟨(0, 0, 0), 4704, 4705⟩, ⟨(1, 0, 0), 4708, 4709⟩, ⟨(2, 0, 0), 4714, 4715⟩]

theorem le_family : Family homogeneousTable 4717
    ((Reserved.generatedFamilies.lookup (.str .anonymous "LE")).get rfl) := by
  refine ⟨⟨4701, 4700, 4718, leItems, ⟨(0, 0, 0), 4704, 4705⟩, 1, 1, 0, 1, 0, 4693, 694,
    ⟨⟨4716, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [leItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [leItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 4708, 4709⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 4698, 951, .inl ⟨4746, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [leItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def modItems : List Listed :=
  [⟨(0, 0, 0), 5069, 5070⟩, ⟨(1, 0, 0), 5075, 5076⟩, ⟨(2, 0, 0), 5096, 5097⟩]

theorem mod_family : Family homogeneousTable 5099
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Mod")).get rfl) := by
  refine ⟨⟨5066, 5065, 5100, modItems, ⟨(0, 0, 0), 5069, 5070⟩, 1, 1, 0, 1, 0, 5055, 694,
    ⟨⟨5098, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [modItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [modItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5075, 5076⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 5058, 5074, .inl ⟨5169, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [modItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def subItems : List Listed :=
  [⟨(0, 0, 0), 6039, 6040⟩, ⟨(1, 0, 0), 6043, 6044⟩, ⟨(2, 0, 0), 6049, 6050⟩]

theorem sub_family : Family homogeneousTable 6052
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Sub")).get rfl) := by
  refine ⟨⟨6036, 6035, 6053, subItems, ⟨(0, 0, 0), 6039, 6040⟩, 1, 1, 0, 1, 0, 6030, 694,
    ⟨⟨6051, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [subItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [subItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6043, 6044⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 6033, 5074, .inl ⟨6120, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [subItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def addItems : List Listed :=
  [⟨(0, 0, 0), 6272, 6273⟩, ⟨(1, 0, 0), 6276, 6277⟩, ⟨(2, 0, 0), 6282, 6283⟩]

theorem add_family : Family homogeneousTable 6285
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Add")).get rfl) := by
  refine ⟨⟨6269, 6268, 6286, addItems, ⟨(0, 0, 0), 6272, 6273⟩, 1, 1, 0, 1, 0, 6263, 694,
    ⟨⟨6284, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [addItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [addItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6276, 6277⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 6266, 5074, .inl ⟨6352, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [addItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def divItems : List Listed :=
  [⟨(0, 0, 0), 6647, 6648⟩, ⟨(1, 0, 0), 6651, 6652⟩, ⟨(2, 0, 0), 6657, 6658⟩]

theorem div_family : Family homogeneousTable 6660
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Div")).get rfl) := by
  refine ⟨⟨6644, 6643, 6661, divItems, ⟨(0, 0, 0), 6647, 6648⟩, 1, 1, 0, 1, 0, 6638, 694,
    ⟨⟨6659, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [divItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [divItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6651, 6652⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 6641, 5074, .inl ⟨6727, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [divItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def bEqItems : List Listed :=
  [⟨(0, 0, 0), 8359, 8360⟩, ⟨(1, 0, 0), 8365, 8366⟩, ⟨(2, 0, 0), 8388, 8389⟩]

theorem bEq_family : Family homogeneousTable 8391
    ((Reserved.generatedFamilies.lookup (.str .anonymous "BEq")).get rfl) := by
  refine ⟨⟨8356, 8355, 8392, bEqItems, ⟨(0, 0, 0), 8359, 8360⟩, 1, 1, 0, 1, 0, 8345, 694,
    ⟨⟨8390, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [bEqItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [bEqItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 8365, 8366⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 8348, 8364, .inl ⟨8446, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [bEqItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def mulItems : List Listed :=
  [⟨(0, 0, 0), 8572, 8573⟩, ⟨(1, 0, 0), 8576, 8577⟩, ⟨(2, 0, 0), 8582, 8583⟩]

theorem mul_family : Family homogeneousTable 8585
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Mul")).get rfl) := by
  refine ⟨⟨8569, 8568, 8586, mulItems, ⟨(0, 0, 0), 8572, 8573⟩, 1, 1, 0, 1, 0, 8563, 694,
    ⟨⟨8584, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [mulItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [mulItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 8576, 8577⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 8566, 5074, .inl ⟨8652, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [mulItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames.Catalog
