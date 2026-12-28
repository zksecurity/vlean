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
  (588, [7, 564, 547]),
  (593, [58, 543]),
  (613, [15, 612]),
  (691, [2, 543]),
  (692, [5, 691]),
  (694, [9, 692, 692]),
  (730, [6, 525, 593]),
  (739, [7, 730, 564]),
  (751, [81]),
  (813, [85, 543, 751]),
  (837, [15, 836]),
  (839, [6, 837, 593]),
  (841, [7, 839, 547]),
  (846, [72, 845]),
  (851, [87, 689, 694]),
  (852, [41, 851]),
  (856, [9, 841, 739]),
  (857, [9, 692, 856]),
  (858, [88, 696, 857]),
  (859, [43, 858]),
  (891, [48, 890]),
  (892, [86, 852, 859, 891]),
  (893, [18, 846, 892]),
  (894, [15, 893]),
  (896, [58, 459]),
  (897, [6, 894, 896]),
  (912, [6, 613, 504]),
  (914, [9, 912, 499]),
  (996, [97, 929, 987, 995]),
  (998, [6, 996, 896]),
  (1000, [7, 998, 912]),
  (1073, [7, 527, 564]),
  (1077, [7, 527, 554]),
  (1181, [101, 1005, 1009, 1180]),
  (1183, [6, 1181, 504]),
  (1184, [7, 1000, 1183]),
  (1186, [7, 1184, 547]),
  (1188, [7, 1186, 564]),
  (1194, [93, 1193]),
  (1198, [111, 920, 914]),
  (1199, [41, 1198]),
  (1202, [9, 1188, 1077]),
  (1203, [9, 912, 1202]),
  (1204, [9, 912, 1203]),
  (1205, [109, 923, 1204]),
  (1206, [43, 1205]),
  (1243, [48, 1242]),
  (1244, [86, 1199, 1206, 1243]),
  (1245, [18, 1194, 1244]),
  (1246, [15, 1245]),
  (1248, [6, 1246, 504]),
  (1422, [113, 1254, 1412, 1421]),
  (1426, [120, 459, 459, 459]),
  (1427, [6, 1422, 1426]),
  (1429, [7, 1427, 912]),
  (1431, [7, 1429, 912]),
  (1433, [7, 1431, 912]),
  (1471, [6, 525, 813]),
  (1596, [125, 1438, 1551, 1595]),
  (1599, [85, 459, 459]),
  (1600, [6, 1596, 1599]),
  (1602, [7, 1600, 912]),
  (1604, [7, 1602, 912]),
  (1708, [97, 1608, 1671, 1707]),
  (1710, [6, 1708, 896]),
  (1712, [7, 1710, 912]),
  (1742, [3, 498, 543]),
  (1766, [141, 1765]),
  (1770, [144, 1759, 544]),
  (1771, [41, 1770]),
  (1775, [145, 1763, 730]),
  (1776, [43, 1775]),
  (1796, [48, 1795]),
  (1797, [86, 1771, 1776, 1796]),
  (1798, [18, 1766, 1797]),
  (1799, [15, 1798]),
  (1809, [5, 751]),
  (1812, [3, 1742, 751]),
  (1813, [5, 1812]),
  (1814, [9, 1809, 1813]),
  (1815, [9, 544, 1814]),
  (1827, [128, 1826]),
  (1830, [130, 1807, 1815]),
  (1831, [41, 1830]),
  (1835, [7, 1471, 558]),
  (1837, [7, 1835, 554]),
  (1838, [9, 564, 1837]),
  (1839, [9, 564, 1838]),
  (1840, [9, 1809, 1839]),
  (1841, [9, 544, 1840]),
  (1842, [148, 1817, 1841]),
  (1843, [43, 1842]),
  (1876, [48, 1875]),
  (1877, [86, 1831, 1843, 1876]),
  (1878, [18, 1827, 1877]),
  (1879, [15, 1878]),
  (1933, [59, 1878]),
  (1946, [59, 1798]),
  (2122, [97, 2034, 2114, 2121]),
  (2124, [6, 2122, 896]),
  (2126, [7, 2124, 912]),
  (2152, [101, 2133, 2140, 2151]),
  (2154, [6, 2152, 504]),
  (2449, [101, 1716, 1720, 2448]),
  (2451, [6, 2449, 504]),
  (2452, [7, 1712, 2451]),
  (2453, [7, 1604, 2452]),
  (2454, [7, 1433, 2453]),
  (2456, [167]),
  (2457, [7, 2126, 2456]),
  (2459, [7, 2154, 2456]),
  (2460, [7, 2457, 2459]),
  (2461, [7, 2454, 2460]),
  (2463, [7, 2461, 547]),
  (2464, [7, 1248, 2463]),
  (2469, [93, 2468]),
  (2472, [111, 909, 914]),
  (2473, [41, 2472]),
  (2477, [9, 2464, 1073]),
  (2478, [9, 912, 2477]),
  (2479, [168, 917, 2478]),
  (2480, [43, 2479]),
  (2507, [48, 2506]),
  (2508, [86, 2473, 2480, 2507]),
  (2509, [18, 2469, 2508]),
  (2510, [15, 2509]),
  (2512, [6, 2510, 504]),
  (2514, [169]),
  (2515, [7, 2126, 2514]),
  (2517, [7, 2154, 2514]),
  (2518, [7, 2515, 2517]),
  (2519, [7, 2512, 2518]),
  (2523, [35, 2522]),
  (2527, [170, 900, 499]),
  (2528, [41, 2527]),
  (2531, [9, 2519, 527]),
  (2532, [47, 905, 2531]),
  (2533, [43, 2532]),
  (2553, [48, 2552]),
  (2554, [86, 2528, 2533, 2553]),
  (2555, [18, 2523, 2554]),
  (2556, [15, 2555]),
  (2558, [6, 2556, 504]),
  (2559, [7, 897, 2558]),
  (2563, [35, 2562]),
  (2566, [170, 681, 499]),
  (2567, [41, 2566]),
  (2570, [9, 2559, 527]),
  (2571, [47, 685, 2570]),
  (2572, [43, 2571]),
  (2588, [48, 2587]),
  (2589, [86, 2567, 2572, 2588]),
  (2590, [18, 2563, 2589]),
  (2591, [15, 2590]),
  (2619, [177]),
  (2620, [7, 2126, 2619]),
  (2622, [7, 2154, 2619]),
  (2623, [7, 2620, 2622]),
  (2624, [7, 2512, 2623]),
  (2628, [35, 2627]),
  (2631, [170, 2613, 499]),
  (2632, [41, 2631]),
  (2635, [9, 2624, 527]),
  (2636, [47, 2617, 2635]),
  (2637, [43, 2636]),
  (2653, [48, 2652]),
  (2654, [86, 2632, 2637, 2653]),
  (2655, [18, 2628, 2654]),
  (2656, [15, 2655]),
  (3468, [59, 2590]),
  (3554, [59, 893]),
  (4954, [59, 2555]),
  (4964, [59, 2509]),
  (4985, [59, 1245]),
  (7246, [59, 2655]),
  (7404, [9, 547, 1809]),
  (7406, [9, 7404, 1813]),
  (7407, [9, 544, 7406]),
  (7417, [128, 7416]),
  (7420, [130, 7402, 7407]),
  (7421, [41, 7420]),
  (7424, [9, 588, 1837]),
  (7425, [9, 564, 7424]),
  (7426, [9, 7404, 7425]),
  (7427, [9, 544, 7426]),
  (7428, [148, 7409, 7427]),
  (7429, [43, 7428]),
  (7454, [48, 7453]),
  (7455, [86, 7421, 7429, 7454]),
  (7456, [18, 7417, 7455]),
  (7457, [15, 7456]),
  (7903, [59, 7456])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem dataTable_checked : checkTable dataTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def arrayItems : List Listed :=
  [⟨(0, 0, 0), 851, 852⟩, ⟨(1, 0, 0), 858, 859⟩, ⟨(2, 0, 0), 890, 891⟩]

theorem array_family : Family dataTable 893
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Array")).get rfl) := by
  refine ⟨⟨846, 845, 894, arrayItems, ⟨(0, 0, 0), 851, 852⟩, 1, 1, 0, 1, 0, 689, 694,
    ⟨⟨892, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [arrayItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [arrayItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 858, 859⟩, #v[69, 1, 1, 1, 0, 0, 0, 0], 696, 857, .inl ⟨3554, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [arrayItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def finItems : List Listed :=
  [⟨(0, 0, 0), 1198, 1199⟩, ⟨(1, 0, 0), 1205, 1206⟩, ⟨(2, 0, 0), 1242, 1243⟩]

theorem fin_family : Family dataTable 1245
    ((Reserved.generatedFamilies.lookup (.str .anonymous "Fin")).get rfl) := by
  refine ⟨⟨1194, 1193, 1246, finItems, ⟨(0, 0, 0), 1198, 1199⟩, 0, 1, 0, 1, 0, 920, 914,
    ⟨⟨1244, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [finItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [finItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1205, 1206⟩, #v[69, 0, 1, 2, 0, 0, 0, 0], 923, 1204, .inl ⟨4985, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [finItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def pUnitItems : List Listed :=
  [⟨(0, 0, 0), 1770, 1771⟩, ⟨(1, 0, 0), 1775, 1776⟩, ⟨(2, 0, 0), 1795, 1796⟩]

theorem pUnit_family : Family dataTable 1798
    ((Reserved.generatedFamilies.lookup (.str .anonymous "PUnit")).get rfl) := by
  refine ⟨⟨1766, 1765, 1799, pUnitItems, ⟨(0, 0, 0), 1770, 1771⟩, 1, 0, 0, 1, 0, 1759, 544,
    ⟨⟨1797, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [pUnitItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [pUnitItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1775, 1776⟩, #v[69, 1, 0, 0, 0, 0, 0, 0], 1763, 730, .inl ⟨1946, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [pUnitItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def pProdItems : List Listed :=
  [⟨(0, 0, 0), 1830, 1831⟩, ⟨(1, 0, 0), 1842, 1843⟩, ⟨(2, 0, 0), 1875, 1876⟩]

theorem pProd_family : Family dataTable 1878
    ((Reserved.generatedFamilies.lookup (.str .anonymous "PProd")).get rfl) := by
  refine ⟨⟨1827, 1826, 1879, pProdItems, ⟨(0, 0, 0), 1830, 1831⟩, 2, 2, 0, 1, 0, 1807, 1815,
    ⟨⟨1877, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [pProdItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [pProdItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 1842, 1843⟩, #v[69, 2, 2, 2, 0, 0, 0, 0], 1817, 1841, .inl ⟨1933, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [pProdItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def bitVecItems : List Listed :=
  [⟨(0, 0, 0), 2472, 2473⟩, ⟨(1, 0, 0), 2479, 2480⟩, ⟨(2, 0, 0), 2506, 2507⟩]

theorem bitVec_family : Family dataTable 2509
    ((Reserved.generatedFamilies.lookup (.str .anonymous "BitVec")).get rfl) := by
  refine ⟨⟨2469, 2468, 2510, bitVecItems, ⟨(0, 0, 0), 2472, 2473⟩, 0, 1, 0, 1, 0, 909, 914,
    ⟨⟨2508, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [bitVecItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [bitVecItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2479, 2480⟩, #v[69, 0, 1, 1, 0, 0, 0, 0], 917, 2478, .inl ⟨4964, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [bitVecItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def uInt8Items : List Listed :=
  [⟨(0, 0, 0), 2527, 2528⟩, ⟨(1, 0, 0), 2532, 2533⟩, ⟨(2, 0, 0), 2552, 2553⟩]

theorem uInt8_family : Family dataTable 2555
    ((Reserved.generatedFamilies.lookup (.str .anonymous "UInt8")).get rfl) := by
  refine ⟨⟨2523, 2522, 2556, uInt8Items, ⟨(0, 0, 0), 2527, 2528⟩, 0, 0, 0, 1, 0, 900, 499,
    ⟨⟨2554, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [uInt8Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [uInt8Items, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2532, 2533⟩, #v[69, 0, 0, 1, 0, 0, 0, 0], 905, 2531, .inl ⟨4954, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [uInt8Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def byteArrayItems : List Listed :=
  [⟨(0, 0, 0), 2566, 2567⟩, ⟨(1, 0, 0), 2571, 2572⟩, ⟨(2, 0, 0), 2587, 2588⟩]

theorem byteArray_family : Family dataTable 2590
    ((Reserved.generatedFamilies.lookup (.str .anonymous "ByteArray")).get rfl) := by
  refine ⟨⟨2563, 2562, 2591, byteArrayItems, ⟨(0, 0, 0), 2566, 2567⟩, 0, 0, 0, 1, 0, 681, 499,
    ⟨⟨2589, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [byteArrayItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [byteArrayItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2571, 2572⟩, #v[69, 0, 0, 1, 0, 0, 0, 0], 685, 2570, .inl ⟨3468, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [byteArrayItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def uInt32Items : List Listed :=
  [⟨(0, 0, 0), 2631, 2632⟩, ⟨(1, 0, 0), 2636, 2637⟩, ⟨(2, 0, 0), 2652, 2653⟩]

theorem uInt32_family : Family dataTable 2655
    ((Reserved.generatedFamilies.lookup (.str .anonymous "UInt32")).get rfl) := by
  refine ⟨⟨2628, 2627, 2656, uInt32Items, ⟨(0, 0, 0), 2631, 2632⟩, 0, 0, 0, 1, 0, 2613, 499,
    ⟨⟨2654, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [uInt32Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [uInt32Items, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 2636, 2637⟩, #v[69, 0, 0, 1, 0, 0, 0, 0], 2617, 2635, .inl ⟨7246, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [uInt32Items], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

def pSigmaItems : List Listed :=
  [⟨(0, 0, 0), 7420, 7421⟩, ⟨(1, 0, 0), 7428, 7429⟩, ⟨(2, 0, 0), 7453, 7454⟩]

theorem pSigma_family : Family dataTable 7456
    ((Reserved.generatedFamilies.lookup (.str .anonymous "PSigma")).get rfl) := by
  refine ⟨⟨7417, 7416, 7457, pSigmaItems, ⟨(0, 0, 0), 7420, 7421⟩, 2, 2, 0, 1, 0, 7402, 7407,
    ⟨⟨7455, 3, (2, 0, 0), ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, by decide⟩, ?_, by decide⟩,
    ⟨_, rfl, rfl⟩, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    ⟨by simp [pSigmaItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩, ?_⟩, rfl⟩
  · simp only [pSigmaItems, List.forall_mem_cons]
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp⟩
  · intro j c found
    match j, found with
    | 0, found =>
      cases found
      exact ⟨⟨(1, 0, 0), 7428, 7429⟩, #v[69, 2, 2, 2, 0, 0, 0, 0], 7409, 7427, .inl ⟨7903, ⟨_, rfl, rfl⟩, rfl⟩, rfl,
        ⟨by simp [pSigmaItems], ⟨_, rfl, rfl⟩, ⟨40, rfl⟩⟩⟩
    | _ + 1, found => cases found

end VLean.EndToEnd.ReservedNames.Catalog
