import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Family

/-! The catalog records of the data types that numbers, characters and strings use.
Every row of the table is compared with the generated setup steps, and every
decoded type with the reference record. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Core.Admission
open Pins (Table checkTable)
open private flat from Proof.EndToEnd.Readback.Pins.Trace

def dataTable : Table := [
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
  (589, [7, 565, 548]),
  (594, [58, 544]),
  (614, [15, 613]),
  (692, [2, 544]),
  (693, [5, 692]),
  (695, [9, 693, 693]),
  (731, [6, 526, 594]),
  (740, [7, 731, 565]),
  (752, [81]),
  (814, [85, 544, 752]),
  (838, [15, 837]),
  (840, [6, 838, 594]),
  (842, [7, 840, 548]),
  (847, [72, 846]),
  (852, [87, 690, 695]),
  (853, [41, 852]),
  (857, [9, 842, 740]),
  (858, [9, 693, 857]),
  (859, [88, 697, 858]),
  (860, [43, 859]),
  (892, [48, 891]),
  (893, [86, 853, 860, 892]),
  (894, [18, 847, 893]),
  (895, [15, 894]),
  (897, [58, 460]),
  (898, [6, 895, 897]),
  (913, [6, 614, 505]),
  (915, [9, 913, 500]),
  (997, [97, 930, 988, 996]),
  (999, [6, 997, 897]),
  (1001, [7, 999, 913]),
  (1074, [7, 528, 565]),
  (1078, [7, 528, 555]),
  (1182, [101, 1006, 1010, 1181]),
  (1184, [6, 1182, 505]),
  (1185, [7, 1001, 1184]),
  (1187, [7, 1185, 548]),
  (1189, [7, 1187, 565]),
  (1195, [93, 1194]),
  (1199, [111, 921, 915]),
  (1200, [41, 1199]),
  (1203, [9, 1189, 1078]),
  (1204, [9, 913, 1203]),
  (1205, [9, 913, 1204]),
  (1206, [109, 924, 1205]),
  (1207, [43, 1206]),
  (1244, [48, 1243]),
  (1245, [86, 1200, 1207, 1244]),
  (1246, [18, 1195, 1245]),
  (1247, [15, 1246]),
  (1249, [6, 1247, 505]),
  (1423, [113, 1255, 1413, 1422]),
  (1427, [120, 460, 460, 460]),
  (1428, [6, 1423, 1427]),
  (1430, [7, 1428, 913]),
  (1432, [7, 1430, 913]),
  (1434, [7, 1432, 913]),
  (1472, [6, 526, 814]),
  (1597, [125, 1439, 1552, 1596]),
  (1600, [85, 460, 460]),
  (1601, [6, 1597, 1600]),
  (1603, [7, 1601, 913]),
  (1605, [7, 1603, 913]),
  (1709, [97, 1609, 1672, 1708]),
  (1711, [6, 1709, 897]),
  (1713, [7, 1711, 913]),
  (1743, [3, 499, 544]),
  (1767, [141, 1766]),
  (1771, [144, 1760, 545]),
  (1772, [41, 1771]),
  (1776, [145, 1764, 731]),
  (1777, [43, 1776]),
  (1797, [48, 1796]),
  (1798, [86, 1772, 1777, 1797]),
  (1799, [18, 1767, 1798]),
  (1800, [15, 1799]),
  (1810, [5, 752]),
  (1813, [3, 1743, 752]),
  (1814, [5, 1813]),
  (1815, [9, 1810, 1814]),
  (1816, [9, 545, 1815]),
  (1828, [128, 1827]),
  (1831, [130, 1808, 1816]),
  (1832, [41, 1831]),
  (1836, [7, 1472, 559]),
  (1838, [7, 1836, 555]),
  (1839, [9, 565, 1838]),
  (1840, [9, 565, 1839]),
  (1841, [9, 1810, 1840]),
  (1842, [9, 545, 1841]),
  (1843, [148, 1818, 1842]),
  (1844, [43, 1843]),
  (1877, [48, 1876]),
  (1878, [86, 1832, 1844, 1877]),
  (1879, [18, 1828, 1878]),
  (1880, [15, 1879]),
  (1934, [59, 1879]),
  (1947, [59, 1799]),
  (2123, [97, 2035, 2115, 2122]),
  (2125, [6, 2123, 897]),
  (2127, [7, 2125, 913]),
  (2153, [101, 2134, 2141, 2152]),
  (2155, [6, 2153, 505]),
  (2450, [101, 1717, 1721, 2449]),
  (2452, [6, 2450, 505]),
  (2453, [7, 1713, 2452]),
  (2454, [7, 1605, 2453]),
  (2455, [7, 1434, 2454]),
  (2457, [168]),
  (2458, [7, 2127, 2457]),
  (2460, [7, 2155, 2457]),
  (2461, [7, 2458, 2460]),
  (2462, [7, 2455, 2461]),
  (2464, [7, 2462, 548]),
  (2465, [7, 1249, 2464]),
  (2470, [93, 2469]),
  (2473, [111, 910, 915]),
  (2474, [41, 2473]),
  (2478, [9, 2465, 1074]),
  (2479, [9, 913, 2478]),
  (2480, [169, 918, 2479]),
  (2481, [43, 2480]),
  (2508, [48, 2507]),
  (2509, [86, 2474, 2481, 2508]),
  (2510, [18, 2470, 2509]),
  (2511, [15, 2510]),
  (2513, [6, 2511, 505]),
  (2515, [170]),
  (2516, [7, 2127, 2515]),
  (2518, [7, 2155, 2515]),
  (2519, [7, 2516, 2518]),
  (2520, [7, 2513, 2519]),
  (2524, [35, 2523]),
  (2528, [171, 901, 500]),
  (2529, [41, 2528]),
  (2532, [9, 2520, 528]),
  (2533, [47, 906, 2532]),
  (2534, [43, 2533]),
  (2554, [48, 2553]),
  (2555, [86, 2529, 2534, 2554]),
  (2556, [18, 2524, 2555]),
  (2557, [15, 2556]),
  (2559, [6, 2557, 505]),
  (2560, [7, 898, 2559]),
  (2564, [35, 2563]),
  (2567, [171, 682, 500]),
  (2568, [41, 2567]),
  (2571, [9, 2560, 528]),
  (2572, [47, 686, 2571]),
  (2573, [43, 2572]),
  (2589, [48, 2588]),
  (2590, [86, 2568, 2573, 2589]),
  (2591, [18, 2564, 2590]),
  (2592, [15, 2591]),
  (2620, [178]),
  (2621, [7, 2127, 2620]),
  (2623, [7, 2155, 2620]),
  (2624, [7, 2621, 2623]),
  (2625, [7, 2513, 2624]),
  (2629, [35, 2628]),
  (2632, [171, 2614, 500]),
  (2633, [41, 2632]),
  (2636, [9, 2625, 528]),
  (2637, [47, 2618, 2636]),
  (2638, [43, 2637]),
  (2654, [48, 2653]),
  (2655, [86, 2633, 2638, 2654]),
  (2656, [18, 2629, 2655]),
  (2657, [15, 2656]),
  (3469, [59, 2591]),
  (3555, [59, 894]),
  (4955, [59, 2556]),
  (4965, [59, 2510]),
  (4986, [59, 1246]),
  (7247, [59, 2656]),
  (7405, [9, 548, 1810]),
  (7407, [9, 7405, 1814]),
  (7408, [9, 545, 7407]),
  (7418, [128, 7417]),
  (7421, [130, 7403, 7408]),
  (7422, [41, 7421]),
  (7425, [9, 589, 1838]),
  (7426, [9, 565, 7425]),
  (7427, [9, 7405, 7426]),
  (7428, [9, 545, 7427]),
  (7429, [148, 7410, 7428]),
  (7430, [43, 7429]),
  (7455, [48, 7454]),
  (7456, [86, 7422, 7430, 7455]),
  (7457, [18, 7418, 7456]),
  (7458, [15, 7457]),
  (7904, [59, 7457])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem dataTable_checked : checkTable dataTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def arrayItems : List Listed :=
  [⟨(0, 0, 0), 852, 853⟩, ⟨(1, 0, 0), 859, 860⟩, ⟨(2, 0, 0), 891, 892⟩]

theorem array_family : Family dataTable 894
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Array")).get rfl) := by
  refine ⟨⟨847, 846, 895, arrayItems, ⟨(0, 0, 0), 852, 853⟩, 1, 1, 0, 1, 0, 690, 695,
    ⟨⟨893, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [arrayItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [arrayItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 859, 860⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 697, 858, .inl ⟨3555, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [arrayItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def finItems : List Listed :=
  [⟨(0, 0, 0), 1199, 1200⟩, ⟨(1, 0, 0), 1206, 1207⟩, ⟨(2, 0, 0), 1243, 1244⟩]

theorem fin_family : Family dataTable 1246
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Fin")).get rfl) := by
  refine ⟨⟨1195, 1194, 1247, finItems, ⟨(0, 0, 0), 1199, 1200⟩, 0, 1, 0, 1, 0, 921, 915,
    ⟨⟨1245, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [finItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [finItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1206, 1207⟩, #v[69, 0, 1, 2, 0, 0, 0, 0], 924, 1205, .inl ⟨4986, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [finItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def pUnitItems : List Listed :=
  [⟨(0, 0, 0), 1771, 1772⟩, ⟨(1, 0, 0), 1776, 1777⟩, ⟨(2, 0, 0), 1796, 1797⟩]

theorem pUnit_family : Family dataTable 1799
    ((Reserved.generatedFamilies.lookup (.str .anonymous "PUnit")).get rfl) := by
  refine ⟨⟨1767, 1766, 1800, pUnitItems, ⟨(0, 0, 0), 1771, 1772⟩, 1, 0, 0, 1, 0, 1760, 545,
    ⟨⟨1798, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [pUnitItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [pUnitItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1776, 1777⟩, #v[69, 1, 0, 0, 0, 0, 0, 0], 1764, 731, .inl ⟨1947, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [pUnitItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def pProdItems : List Listed :=
  [⟨(0, 0, 0), 1831, 1832⟩, ⟨(1, 0, 0), 1843, 1844⟩, ⟨(2, 0, 0), 1876, 1877⟩]

theorem pProd_family : Family dataTable 1879
    ((Reserved.generatedFamilies.lookup (.str .anonymous "PProd")).get rfl) := by
  refine ⟨⟨1828, 1827, 1880, pProdItems, ⟨(0, 0, 0), 1831, 1832⟩, 2, 2, 0, 1, 0, 1808, 1816,
    ⟨⟨1878, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [pProdItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [pProdItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1843, 1844⟩, #v[69, 2, 2, 2, 0, 0, 0, 0], 1818, 1842, .inl ⟨1934, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [pProdItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def bitVecItems : List Listed :=
  [⟨(0, 0, 0), 2473, 2474⟩, ⟨(1, 0, 0), 2480, 2481⟩, ⟨(2, 0, 0), 2507, 2508⟩]

theorem bitVec_family : Family dataTable 2510
    ((Reserved.generatedFamilies.lookup (.str .anonymous "BitVec")).get rfl) := by
  refine ⟨⟨2470, 2469, 2511, bitVecItems, ⟨(0, 0, 0), 2473, 2474⟩, 0, 1, 0, 1, 0, 910, 915,
    ⟨⟨2509, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [bitVecItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [bitVecItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2480, 2481⟩, #v[69, 0, 1, 1, 0, 0, 0, 0], 918, 2479, .inl ⟨4965, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [bitVecItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def uInt8Items : List Listed :=
  [⟨(0, 0, 0), 2528, 2529⟩, ⟨(1, 0, 0), 2533, 2534⟩, ⟨(2, 0, 0), 2553, 2554⟩]

theorem uInt8_family : Family dataTable 2556
    ((Reserved.generatedFamilies.lookup (.str .anonymous "UInt8")).get rfl) := by
  refine ⟨⟨2524, 2523, 2557, uInt8Items, ⟨(0, 0, 0), 2528, 2529⟩, 0, 0, 0, 1, 0, 901, 500,
    ⟨⟨2555, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [uInt8Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [uInt8Items, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2533, 2534⟩, #v[69, 0, 0, 1, 0, 0, 0, 0], 906, 2532, .inl ⟨4955, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [uInt8Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def byteArrayItems : List Listed :=
  [⟨(0, 0, 0), 2567, 2568⟩, ⟨(1, 0, 0), 2572, 2573⟩, ⟨(2, 0, 0), 2588, 2589⟩]

theorem byteArray_family : Family dataTable 2591
    ((Reserved.generatedFamilies.lookup (.str .anonymous "ByteArray")).get rfl) := by
  refine ⟨⟨2564, 2563, 2592, byteArrayItems, ⟨(0, 0, 0), 2567, 2568⟩, 0, 0, 0, 1, 0, 682, 500,
    ⟨⟨2590, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [byteArrayItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [byteArrayItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2572, 2573⟩, #v[69, 0, 0, 1, 0, 0, 0, 0], 686, 2571, .inl ⟨3469, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [byteArrayItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def uInt32Items : List Listed :=
  [⟨(0, 0, 0), 2632, 2633⟩, ⟨(1, 0, 0), 2637, 2638⟩, ⟨(2, 0, 0), 2653, 2654⟩]

theorem uInt32_family : Family dataTable 2656
    ((Reserved.generatedFamilies.lookup (.str .anonymous "UInt32")).get rfl) := by
  refine ⟨⟨2629, 2628, 2657, uInt32Items, ⟨(0, 0, 0), 2632, 2633⟩, 0, 0, 0, 1, 0, 2614, 500,
    ⟨⟨2655, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [uInt32Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [uInt32Items, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2637, 2638⟩, #v[69, 0, 0, 1, 0, 0, 0, 0], 2618, 2636, .inl ⟨7247, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [uInt32Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def pSigmaItems : List Listed :=
  [⟨(0, 0, 0), 7421, 7422⟩, ⟨(1, 0, 0), 7429, 7430⟩, ⟨(2, 0, 0), 7454, 7455⟩]

theorem pSigma_family : Family dataTable 7457
    ((Reserved.generatedFamilies.lookup (.str .anonymous "PSigma")).get rfl) := by
  refine ⟨⟨7418, 7417, 7458, pSigmaItems, ⟨(0, 0, 0), 7421, 7422⟩, 2, 2, 0, 1, 0, 7403, 7408,
    ⟨⟨7456, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [pSigmaItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [pSigmaItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 7429, 7430⟩, #v[69, 2, 2, 2, 0, 0, 0, 0], 7410, 7428, .inl ⟨7904, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [pSigmaItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames.Catalog
