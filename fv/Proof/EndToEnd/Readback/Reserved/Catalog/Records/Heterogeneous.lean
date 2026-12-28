import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Family

/-! The catalog records of the heterogeneous operator classes.
Every row of the table is compared with the generated setup steps, and every
decoded type with the reference record. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Core.Admission
open Pins (Table checkTable)
open private flat from Proof.EndToEnd.Readback.Pins.Trace

def heterogeneousTable : Table := [
  (525, [45]),
  (543, [50]),
  (554, [53]),
  (558, [54]),
  (564, [56]),
  (691, [2, 543]),
  (692, [5, 691]),
  (751, [81]),
  (752, [2, 751]),
  (753, [5, 752]),
  (1265, [97, 1258, 1261, 1264]),
  (1267, [118]),
  (1268, [2, 1267]),
  (1269, [2, 1268]),
  (1270, [58, 1269]),
  (1271, [6, 1265, 1270]),
  (1273, [5, 1268]),
  (1274, [7, 1271, 1273]),
  (1279, [3, 691, 752]),
  (1281, [3, 1279, 1268]),
  (1282, [5, 1281]),
  (1283, [9, 1274, 1282]),
  (1284, [9, 753, 1283]),
  (1285, [9, 692, 1284]),
  (1289, [9, 554, 554]),
  (1290, [9, 554, 1289]),
  (1295, [120, 543, 751, 1267]),
  (1308, [119, 1307]),
  (1312, [121, 1253, 1285]),
  (1313, [41, 1312]),
  (1317, [6, 525, 1295]),
  (1319, [7, 1317, 558]),
  (1321, [7, 1319, 554]),
  (1323, [7, 1321, 564]),
  (1324, [9, 1290, 1323]),
  (1325, [9, 1274, 1324]),
  (1326, [9, 753, 1325]),
  (1327, [9, 692, 1326]),
  (1328, [122, 1287, 1327]),
  (1329, [43, 1328]),
  (1396, [48, 1395]),
  (1397, [86, 1313, 1329, 1396]),
  (1398, [18, 1308, 1397]),
  (1399, [15, 1398]),
  (1554, [59, 1398]),
  (5001, [119, 5000]),
  (5004, [121, 4993, 1285]),
  (5005, [41, 5004]),
  (5008, [122, 4998, 1327]),
  (5009, [43, 5008]),
  (5015, [48, 5014]),
  (5016, [86, 5005, 5009, 5015]),
  (5017, [18, 5001, 5016]),
  (5018, [15, 5017]),
  (5119, [59, 5017]),
  (5976, [119, 5975]),
  (5979, [121, 5968, 1285]),
  (5980, [41, 5979]),
  (5983, [122, 5973, 1327]),
  (5984, [43, 5983]),
  (5990, [48, 5989]),
  (5991, [86, 5980, 5984, 5990]),
  (5992, [18, 5976, 5991]),
  (5993, [15, 5992]),
  (6070, [59, 5992]),
  (6209, [119, 6208]),
  (6212, [121, 6201, 1285]),
  (6213, [41, 6212]),
  (6216, [122, 6206, 1327]),
  (6217, [43, 6216]),
  (6223, [48, 6222]),
  (6224, [86, 6213, 6217, 6223]),
  (6225, [18, 6209, 6224]),
  (6226, [15, 6225]),
  (6303, [59, 6225]),
  (6584, [119, 6583]),
  (6587, [121, 6576, 1285]),
  (6588, [41, 6587]),
  (6591, [122, 6581, 1327]),
  (6592, [43, 6591]),
  (6598, [48, 6597]),
  (6599, [86, 6588, 6592, 6598]),
  (6600, [18, 6584, 6599]),
  (6601, [15, 6600]),
  (6678, [59, 6600]),
  (8511, [119, 8510]),
  (8514, [121, 8503, 1285]),
  (8515, [41, 8514]),
  (8518, [122, 8508, 1327]),
  (8519, [43, 8518]),
  (8525, [48, 8524]),
  (8526, [86, 8515, 8519, 8525]),
  (8527, [18, 8511, 8526]),
  (8528, [15, 8527]),
  (8603, [59, 8527])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem heterogeneousTable_checked : checkTable heterogeneousTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def hPowItems : List Listed :=
  [⟨(0, 0, 0), 1312, 1313⟩, ⟨(1, 0, 0), 1328, 1329⟩, ⟨(2, 0, 0), 1395, 1396⟩]

theorem hPow_family : Family heterogeneousTable 1398
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HPow")).get rfl) := by
  refine ⟨⟨1308, 1307, 1399, hPowItems, ⟨(0, 0, 0), 1312, 1313⟩, 3, 3, 0, 1, 0, 1253, 1285,
    ⟨⟨1397, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hPowItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hPowItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1328, 1329⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 1287, 1327, .inl ⟨1554, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hPowItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hModItems : List Listed :=
  [⟨(0, 0, 0), 5004, 5005⟩, ⟨(1, 0, 0), 5008, 5009⟩, ⟨(2, 0, 0), 5014, 5015⟩]

theorem hMod_family : Family heterogeneousTable 5017
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HMod")).get rfl) := by
  refine ⟨⟨5001, 5000, 5018, hModItems, ⟨(0, 0, 0), 5004, 5005⟩, 3, 3, 0, 1, 0, 4993, 1285,
    ⟨⟨5016, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hModItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hModItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5008, 5009⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 4998, 1327, .inl ⟨5119, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hModItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hSubItems : List Listed :=
  [⟨(0, 0, 0), 5979, 5980⟩, ⟨(1, 0, 0), 5983, 5984⟩, ⟨(2, 0, 0), 5989, 5990⟩]

theorem hSub_family : Family heterogeneousTable 5992
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HSub")).get rfl) := by
  refine ⟨⟨5976, 5975, 5993, hSubItems, ⟨(0, 0, 0), 5979, 5980⟩, 3, 3, 0, 1, 0, 5968, 1285,
    ⟨⟨5991, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hSubItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hSubItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5983, 5984⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 5973, 1327, .inl ⟨6070, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hSubItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hAddItems : List Listed :=
  [⟨(0, 0, 0), 6212, 6213⟩, ⟨(1, 0, 0), 6216, 6217⟩, ⟨(2, 0, 0), 6222, 6223⟩]

theorem hAdd_family : Family heterogeneousTable 6225
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HAdd")).get rfl) := by
  refine ⟨⟨6209, 6208, 6226, hAddItems, ⟨(0, 0, 0), 6212, 6213⟩, 3, 3, 0, 1, 0, 6201, 1285,
    ⟨⟨6224, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hAddItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hAddItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6216, 6217⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 6206, 1327, .inl ⟨6303, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hAddItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hDivItems : List Listed :=
  [⟨(0, 0, 0), 6587, 6588⟩, ⟨(1, 0, 0), 6591, 6592⟩, ⟨(2, 0, 0), 6597, 6598⟩]

theorem hDiv_family : Family heterogeneousTable 6600
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HDiv")).get rfl) := by
  refine ⟨⟨6584, 6583, 6601, hDivItems, ⟨(0, 0, 0), 6587, 6588⟩, 3, 3, 0, 1, 0, 6576, 1285,
    ⟨⟨6599, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hDivItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hDivItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6591, 6592⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 6581, 1327, .inl ⟨6678, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hDivItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hMulItems : List Listed :=
  [⟨(0, 0, 0), 8514, 8515⟩, ⟨(1, 0, 0), 8518, 8519⟩, ⟨(2, 0, 0), 8524, 8525⟩]

theorem hMul_family : Family heterogeneousTable 8527
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HMul")).get rfl) := by
  refine ⟨⟨8511, 8510, 8528, hMulItems, ⟨(0, 0, 0), 8514, 8515⟩, 3, 3, 0, 1, 0, 8503, 1285,
    ⟨⟨8526, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hMulItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hMulItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 8518, 8519⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 8508, 1327, .inl ⟨8603, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hMulItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames.Catalog
