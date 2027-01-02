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
  (460, [1]),
  (505, [38]),
  (526, [45]),
  (544, [50]),
  (548, [51]),
  (555, [53]),
  (559, [54]),
  (565, [56]),
  (594, [58, 544]),
  (614, [15, 613]),
  (692, [2, 544]),
  (693, [5, 692]),
  (695, [9, 693, 693]),
  (731, [6, 526, 594]),
  (740, [7, 731, 565]),
  (742, [7, 731, 555]),
  (752, [81]),
  (753, [2, 752]),
  (754, [5, 753]),
  (814, [85, 544, 752]),
  (913, [6, 614, 505]),
  (937, [5, 460]),
  (938, [9, 565, 937]),
  (939, [9, 548, 938]),
  (944, [72, 943]),
  (947, [87, 929, 695]),
  (948, [41, 947]),
  (951, [9, 939, 740]),
  (952, [9, 693, 951]),
  (953, [88, 934, 952]),
  (954, [43, 953]),
  (978, [48, 977]),
  (979, [86, 948, 954, 978]),
  (980, [18, 944, 979]),
  (981, [15, 980]),
  (1012, [59, 980]),
  (1280, [3, 692, 753]),
  (1445, [5, 1280]),
  (1446, [9, 754, 1445]),
  (1447, [9, 693, 1446]),
  (1451, [9, 565, 559]),
  (1452, [9, 565, 1451]),
  (1463, [128, 1462]),
  (1467, [130, 1443, 1447]),
  (1468, [41, 1467]),
  (1472, [6, 526, 814]),
  (1474, [7, 1472, 555]),
  (1476, [7, 1474, 565]),
  (1477, [9, 1452, 1476]),
  (1478, [9, 754, 1477]),
  (1479, [9, 693, 1478]),
  (1480, [131, 1449, 1479]),
  (1481, [43, 1480]),
  (1531, [48, 1530]),
  (1532, [86, 1468, 1481, 1531]),
  (1533, [18, 1463, 1532]),
  (1534, [15, 1533]),
  (1617, [9, 913, 555]),
  (1618, [9, 548, 1617]),
  (1623, [72, 1622]),
  (1626, [87, 1612, 695]),
  (1627, [41, 1626]),
  (1630, [9, 1618, 740]),
  (1631, [9, 693, 1630]),
  (1632, [88, 1615, 1631]),
  (1633, [43, 1632]),
  (1656, [48, 1655]),
  (1657, [86, 1627, 1633, 1656]),
  (1658, [18, 1623, 1657]),
  (1659, [15, 1658]),
  (1675, [59, 1533]),
  (1723, [59, 1658]),
  (2039, [9, 913, 693]),
  (2040, [9, 693, 2039]),
  (2050, [156, 2049]),
  (2054, [157, 2034, 2040]),
  (2055, [41, 2054]),
  (2060, [7, 742, 565]),
  (2061, [9, 565, 2060]),
  (2062, [9, 913, 2061]),
  (2063, [9, 693, 2062]),
  (2064, [158, 2042, 2063]),
  (2065, [43, 2064]),
  (2102, [48, 2101]),
  (2103, [86, 2055, 2065, 2102]),
  (2104, [18, 2050, 2103]),
  (2105, [15, 2104]),
  (2143, [59, 2104]),
  (4387, [15, 668]),
  (4389, [6, 4387, 505]),
  (4702, [72, 4701]),
  (4705, [87, 4694, 695]),
  (4706, [41, 4705]),
  (4709, [88, 4699, 952]),
  (4710, [43, 4709]),
  (4716, [48, 4715]),
  (4717, [86, 4706, 4710, 4716]),
  (4718, [18, 4702, 4717]),
  (4719, [15, 4718]),
  (4747, [59, 4718]),
  (5061, [9, 565, 555]),
  (5062, [9, 548, 5061]),
  (5067, [72, 5066]),
  (5070, [87, 5056, 695]),
  (5071, [41, 5070]),
  (5074, [9, 5062, 740]),
  (5075, [9, 693, 5074]),
  (5076, [88, 5059, 5075]),
  (5077, [43, 5076]),
  (5098, [48, 5097]),
  (5099, [86, 5071, 5077, 5098]),
  (5100, [18, 5067, 5099]),
  (5101, [15, 5100]),
  (5170, [59, 5100]),
  (6037, [72, 6036]),
  (6040, [87, 6031, 695]),
  (6041, [41, 6040]),
  (6044, [88, 6034, 5075]),
  (6045, [43, 6044]),
  (6051, [48, 6050]),
  (6052, [86, 6041, 6045, 6051]),
  (6053, [18, 6037, 6052]),
  (6054, [15, 6053]),
  (6121, [59, 6053]),
  (6270, [72, 6269]),
  (6273, [87, 6264, 695]),
  (6274, [41, 6273]),
  (6277, [88, 6267, 5075]),
  (6278, [43, 6277]),
  (6284, [48, 6283]),
  (6285, [86, 6274, 6278, 6284]),
  (6286, [18, 6270, 6285]),
  (6287, [15, 6286]),
  (6353, [59, 6286]),
  (6645, [72, 6644]),
  (6648, [87, 6639, 695]),
  (6649, [41, 6648]),
  (6652, [88, 6642, 5075]),
  (6653, [43, 6652]),
  (6659, [48, 6658]),
  (6660, [86, 6649, 6653, 6659]),
  (6661, [18, 6645, 6660]),
  (6662, [15, 6661]),
  (6728, [59, 6661]),
  (8351, [9, 565, 4389]),
  (8352, [9, 548, 8351]),
  (8357, [72, 8356]),
  (8360, [87, 8346, 695]),
  (8361, [41, 8360]),
  (8364, [9, 8352, 740]),
  (8365, [9, 693, 8364]),
  (8366, [88, 8349, 8365]),
  (8367, [43, 8366]),
  (8390, [48, 8389]),
  (8391, [86, 8361, 8367, 8390]),
  (8392, [18, 8357, 8391]),
  (8393, [15, 8392]),
  (8447, [59, 8392]),
  (8570, [72, 8569]),
  (8573, [87, 8564, 695]),
  (8574, [41, 8573]),
  (8577, [88, 8567, 5075]),
  (8578, [43, 8577]),
  (8584, [48, 8583]),
  (8585, [86, 8574, 8578, 8584]),
  (8586, [18, 8570, 8585]),
  (8587, [15, 8586]),
  (8653, [59, 8586])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem homogeneousTable_checked : checkTable homogeneousTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def ltItems : List Listed :=
  [⟨(0, 0, 0), 947, 948⟩, ⟨(1, 0, 0), 953, 954⟩, ⟨(2, 0, 0), 977, 978⟩]

theorem lt_family : Family homogeneousTable 980
    ((Reserved.generatedFamilies.lookup (.str .anonymous "LT")).get rfl) := by
  refine ⟨⟨944, 943, 981, ltItems, ⟨(0, 0, 0), 947, 948⟩, 1, 1, 0, 1, 0, 929, 695,
    ⟨⟨979, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [ltItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [ltItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 953, 954⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 934, 952, .inl ⟨1012, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [ltItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def powItems : List Listed :=
  [⟨(0, 0, 0), 1467, 1468⟩, ⟨(1, 0, 0), 1480, 1481⟩, ⟨(2, 0, 0), 1530, 1531⟩]

theorem pow_family : Family homogeneousTable 1533
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Pow")).get rfl) := by
  refine ⟨⟨1463, 1462, 1534, powItems, ⟨(0, 0, 0), 1467, 1468⟩, 2, 2, 0, 1, 0, 1443, 1447,
    ⟨⟨1532, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [powItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [powItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1480, 1481⟩, #v[69, 2, 2, 1, 0, 0, 0, 0], 1449, 1479, .inl ⟨1675, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [powItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def natPowItems : List Listed :=
  [⟨(0, 0, 0), 1626, 1627⟩, ⟨(1, 0, 0), 1632, 1633⟩, ⟨(2, 0, 0), 1655, 1656⟩]

theorem natPow_family : Family homogeneousTable 1658
    ((Reserved.generatedFamilies.lookup (.str .anonymous "NatPow")).get rfl) := by
  refine ⟨⟨1623, 1622, 1659, natPowItems, ⟨(0, 0, 0), 1626, 1627⟩, 1, 1, 0, 1, 0, 1612, 695,
    ⟨⟨1657, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [natPowItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [natPowItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1632, 1633⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 1615, 1631, .inl ⟨1723, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [natPowItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def ofNatItems : List Listed :=
  [⟨(0, 0, 0), 2054, 2055⟩, ⟨(1, 0, 0), 2064, 2065⟩, ⟨(2, 0, 0), 2101, 2102⟩]

theorem ofNat_family : Family homogeneousTable 2104
    ((Reserved.generatedFamilies.lookup (.str .anonymous "OfNat")).get rfl) := by
  refine ⟨⟨2050, 2049, 2105, ofNatItems, ⟨(0, 0, 0), 2054, 2055⟩, 1, 2, 0, 1, 0, 2034, 2040,
    ⟨⟨2103, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [ofNatItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [ofNatItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2064, 2065⟩, #v[69, 1, 2, 1, 0, 0, 0, 0], 2042, 2063, .inl ⟨2143, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [ofNatItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def leItems : List Listed :=
  [⟨(0, 0, 0), 4705, 4706⟩, ⟨(1, 0, 0), 4709, 4710⟩, ⟨(2, 0, 0), 4715, 4716⟩]

theorem le_family : Family homogeneousTable 4718
    ((Reserved.generatedFamilies.lookup (.str .anonymous "LE")).get rfl) := by
  refine ⟨⟨4702, 4701, 4719, leItems, ⟨(0, 0, 0), 4705, 4706⟩, 1, 1, 0, 1, 0, 4694, 695,
    ⟨⟨4717, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [leItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [leItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 4709, 4710⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 4699, 952, .inl ⟨4747, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [leItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def modItems : List Listed :=
  [⟨(0, 0, 0), 5070, 5071⟩, ⟨(1, 0, 0), 5076, 5077⟩, ⟨(2, 0, 0), 5097, 5098⟩]

theorem mod_family : Family homogeneousTable 5100
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Mod")).get rfl) := by
  refine ⟨⟨5067, 5066, 5101, modItems, ⟨(0, 0, 0), 5070, 5071⟩, 1, 1, 0, 1, 0, 5056, 695,
    ⟨⟨5099, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [modItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [modItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 5076, 5077⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 5059, 5075, .inl ⟨5170, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [modItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def subItems : List Listed :=
  [⟨(0, 0, 0), 6040, 6041⟩, ⟨(1, 0, 0), 6044, 6045⟩, ⟨(2, 0, 0), 6050, 6051⟩]

theorem sub_family : Family homogeneousTable 6053
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Sub")).get rfl) := by
  refine ⟨⟨6037, 6036, 6054, subItems, ⟨(0, 0, 0), 6040, 6041⟩, 1, 1, 0, 1, 0, 6031, 695,
    ⟨⟨6052, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [subItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [subItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6044, 6045⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 6034, 5075, .inl ⟨6121, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [subItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def addItems : List Listed :=
  [⟨(0, 0, 0), 6273, 6274⟩, ⟨(1, 0, 0), 6277, 6278⟩, ⟨(2, 0, 0), 6283, 6284⟩]

theorem add_family : Family homogeneousTable 6286
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Add")).get rfl) := by
  refine ⟨⟨6270, 6269, 6287, addItems, ⟨(0, 0, 0), 6273, 6274⟩, 1, 1, 0, 1, 0, 6264, 695,
    ⟨⟨6285, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [addItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [addItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6277, 6278⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 6267, 5075, .inl ⟨6353, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [addItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def divItems : List Listed :=
  [⟨(0, 0, 0), 6648, 6649⟩, ⟨(1, 0, 0), 6652, 6653⟩, ⟨(2, 0, 0), 6658, 6659⟩]

theorem div_family : Family homogeneousTable 6661
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Div")).get rfl) := by
  refine ⟨⟨6645, 6644, 6662, divItems, ⟨(0, 0, 0), 6648, 6649⟩, 1, 1, 0, 1, 0, 6639, 695,
    ⟨⟨6660, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [divItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [divItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 6652, 6653⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 6642, 5075, .inl ⟨6728, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [divItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def bEqItems : List Listed :=
  [⟨(0, 0, 0), 8360, 8361⟩, ⟨(1, 0, 0), 8366, 8367⟩, ⟨(2, 0, 0), 8389, 8390⟩]

theorem bEq_family : Family homogeneousTable 8392
    ((Reserved.generatedFamilies.lookup (.str .anonymous "BEq")).get rfl) := by
  refine ⟨⟨8357, 8356, 8393, bEqItems, ⟨(0, 0, 0), 8360, 8361⟩, 1, 1, 0, 1, 0, 8346, 695,
    ⟨⟨8391, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [bEqItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [bEqItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 8366, 8367⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 8349, 8365, .inl ⟨8447, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [bEqItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def mulItems : List Listed :=
  [⟨(0, 0, 0), 8573, 8574⟩, ⟨(1, 0, 0), 8577, 8578⟩, ⟨(2, 0, 0), 8583, 8584⟩]

theorem mul_family : Family homogeneousTable 8586
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Mul")).get rfl) := by
  refine ⟨⟨8570, 8569, 8587, mulItems, ⟨(0, 0, 0), 8573, 8574⟩, 1, 1, 0, 1, 0, 8564, 695,
    ⟨⟨8585, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [mulItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [mulItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 8577, 8578⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 8567, 5075, .inl ⟨8653, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [mulItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames.Catalog
