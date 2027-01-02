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
  (526, [45]),
  (544, [50]),
  (555, [53]),
  (559, [54]),
  (565, [56]),
  (692, [2, 544]),
  (693, [5, 692]),
  (752, [81]),
  (753, [2, 752]),
  (754, [5, 753]),
  (1266, [97, 1259, 1262, 1265]),
  (1268, [118]),
  (1269, [2, 1268]),
  (1270, [2, 1269]),
  (1271, [58, 1270]),
  (1272, [6, 1266, 1271]),
  (1274, [5, 1269]),
  (1275, [7, 1272, 1274]),
  (1280, [3, 692, 753]),
  (1282, [3, 1280, 1269]),
  (1283, [5, 1282]),
  (1284, [9, 1275, 1283]),
  (1285, [9, 754, 1284]),
  (1286, [9, 693, 1285]),
  (1290, [9, 555, 555]),
  (1291, [9, 555, 1290]),
  (1296, [120, 544, 752, 1268]),
  (1309, [119, 1308]),
  (1313, [121, 1254, 1286]),
  (1314, [41, 1313]),
  (1318, [6, 526, 1296]),
  (1320, [7, 1318, 559]),
  (1322, [7, 1320, 555]),
  (1324, [7, 1322, 565]),
  (1325, [9, 1291, 1324]),
  (1326, [9, 1275, 1325]),
  (1327, [9, 754, 1326]),
  (1328, [9, 693, 1327]),
  (1329, [122, 1288, 1328]),
  (1330, [43, 1329]),
  (1397, [48, 1396]),
  (1398, [86, 1314, 1330, 1397]),
  (1399, [18, 1309, 1398]),
  (1400, [15, 1399]),
  (1555, [59, 1399]),
  (5002, [119, 5001]),
  (5005, [121, 4994, 1286]),
  (5006, [41, 5005]),
  (5009, [122, 4999, 1328]),
  (5010, [43, 5009]),
  (5016, [48, 5015]),
  (5017, [86, 5006, 5010, 5016]),
  (5018, [18, 5002, 5017]),
  (5019, [15, 5018]),
  (5120, [59, 5018]),
  (5977, [119, 5976]),
  (5980, [121, 5969, 1286]),
  (5981, [41, 5980]),
  (5984, [122, 5974, 1328]),
  (5985, [43, 5984]),
  (5991, [48, 5990]),
  (5992, [86, 5981, 5985, 5991]),
  (5993, [18, 5977, 5992]),
  (5994, [15, 5993]),
  (6071, [59, 5993]),
  (6210, [119, 6209]),
  (6213, [121, 6202, 1286]),
  (6214, [41, 6213]),
  (6217, [122, 6207, 1328]),
  (6218, [43, 6217]),
  (6224, [48, 6223]),
  (6225, [86, 6214, 6218, 6224]),
  (6226, [18, 6210, 6225]),
  (6227, [15, 6226]),
  (6304, [59, 6226]),
  (6585, [119, 6584]),
  (6588, [121, 6577, 1286]),
  (6589, [41, 6588]),
  (6592, [122, 6582, 1328]),
  (6593, [43, 6592]),
  (6599, [48, 6598]),
  (6600, [86, 6589, 6593, 6599]),
  (6601, [18, 6585, 6600]),
  (6602, [15, 6601]),
  (6679, [59, 6601]),
  (8512, [119, 8511]),
  (8515, [121, 8504, 1286]),
  (8516, [41, 8515]),
  (8519, [122, 8509, 1328]),
  (8520, [43, 8519]),
  (8526, [48, 8525]),
  (8527, [86, 8516, 8520, 8526]),
  (8528, [18, 8512, 8527]),
  (8529, [15, 8528]),
  (8604, [59, 8528])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem heterogeneousTable_checked : checkTable heterogeneousTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def hPowItems : List Listed :=
  [⟨(0, 0, 0), 1313, 1314⟩, ⟨(1, 0, 0), 1329, 1330⟩, ⟨(2, 0, 0), 1396, 1397⟩]

theorem hPow_family : Family heterogeneousTable 1399
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HPow")).get rfl) := by
  refine ⟨⟨1309, 1308, 1400, hPowItems, ⟨(0, 0, 0), 1313, 1314⟩, 3, 3, 0, 1, 0, 1254, 1286,
    ⟨⟨1398, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hPowItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hPowItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1329, 1330⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 1288, 1328, .inl ⟨1555, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hPowItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hModItems : List Listed :=
  [⟨(0, 0, 0), 5005, 5006⟩, ⟨(1, 0, 0), 5009, 5010⟩, ⟨(2, 0, 0), 5015, 5016⟩]

theorem hMod_family : Family heterogeneousTable 5018
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HMod")).get rfl) := by
  refine ⟨⟨5002, 5001, 5019, hModItems, ⟨(0, 0, 0), 5005, 5006⟩, 3, 3, 0, 1, 0, 4994, 1286,
    ⟨⟨5017, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hModItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hModItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5009, 5010⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 4999, 1328, .inl ⟨5120, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hModItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hSubItems : List Listed :=
  [⟨(0, 0, 0), 5980, 5981⟩, ⟨(1, 0, 0), 5984, 5985⟩, ⟨(2, 0, 0), 5990, 5991⟩]

theorem hSub_family : Family heterogeneousTable 5993
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HSub")).get rfl) := by
  refine ⟨⟨5977, 5976, 5994, hSubItems, ⟨(0, 0, 0), 5980, 5981⟩, 3, 3, 0, 1, 0, 5969, 1286,
    ⟨⟨5992, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hSubItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hSubItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5984, 5985⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 5974, 1328, .inl ⟨6071, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hSubItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hAddItems : List Listed :=
  [⟨(0, 0, 0), 6213, 6214⟩, ⟨(1, 0, 0), 6217, 6218⟩, ⟨(2, 0, 0), 6223, 6224⟩]

theorem hAdd_family : Family heterogeneousTable 6226
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HAdd")).get rfl) := by
  refine ⟨⟨6210, 6209, 6227, hAddItems, ⟨(0, 0, 0), 6213, 6214⟩, 3, 3, 0, 1, 0, 6202, 1286,
    ⟨⟨6225, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hAddItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hAddItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6217, 6218⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 6207, 1328, .inl ⟨6304, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hAddItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hDivItems : List Listed :=
  [⟨(0, 0, 0), 6588, 6589⟩, ⟨(1, 0, 0), 6592, 6593⟩, ⟨(2, 0, 0), 6598, 6599⟩]

theorem hDiv_family : Family heterogeneousTable 6601
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HDiv")).get rfl) := by
  refine ⟨⟨6585, 6584, 6602, hDivItems, ⟨(0, 0, 0), 6588, 6589⟩, 3, 3, 0, 1, 0, 6577, 1286,
    ⟨⟨6600, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hDivItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hDivItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6592, 6593⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 6582, 1328, .inl ⟨6679, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hDivItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def hMulItems : List Listed :=
  [⟨(0, 0, 0), 8515, 8516⟩, ⟨(1, 0, 0), 8519, 8520⟩, ⟨(2, 0, 0), 8525, 8526⟩]

theorem hMul_family : Family heterogeneousTable 8528
    ((Reserved.generatedFamilies.lookup (.str .anonymous "HMul")).get rfl) := by
  refine ⟨⟨8512, 8511, 8529, hMulItems, ⟨(0, 0, 0), 8515, 8516⟩, 3, 3, 0, 1, 0, 8504, 1286,
    ⟨⟨8527, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [hMulItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [hMulItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 8519, 8520⟩, #v[69, 3, 3, 1, 0, 0, 0, 0], 8509, 1328, .inl ⟨8604, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [hMulItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames.Catalog
