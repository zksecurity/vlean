import Proof.EndToEnd.Readback.Recursors.Unprotected.Interface
import Proof.EndToEnd.Readback.Reserved.Catalog

/-! The interface roots of the setup families.

Each family of the reserved checks has a bound root in the setup transcript.
This root hashes the block root and the interface root. The table lists the
nodes of the members of each interface root. All of them have member index
zero, the recursor included. The reduction below checks every edge of the
table against the generated setup. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb)
open Pins (check word ZeroMembers)
open private fetch flat from Proof.EndToEnd.Readback.Pins.Trace
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths

/-- The nodes of a bound root and of its interface root. A member consists of
its digest, its header and its interface. -/
structure Interface where
  bound : Nat
  block : Nat
  root : Nat
  header : Nat
  members : List (Nat × Nat × Nat)

def interfaces : List Interface := [
  ⟨612, 513, 611, 40, [(520, 41, 519), (529, 43, 528), (537, 46, 536), (610, 48, 609)]⟩,
  ⟨667, 630, 666, 40, [(635, 41, 634), (639, 43, 638), (643, 46, 642), (665, 48, 664)]⟩,
  ⟨7029, 6999, 7028, 86, [(7003, 41, 7002), (7009, 43, 7008), (7027, 48, 7026)]⟩,
  ⟨2995, 2961, 2994, 86, [(2965, 41, 2964), (2972, 43, 2971), (2993, 48, 2992)]⟩,
  ⟨836, 721, 835, 40, [(726, 41, 725), (735, 43, 734), (746, 46, 745), (834, 48, 833)]⟩,
  ⟨3070, 3015, 3069, 86, [(3020, 41, 3019), (3031, 43, 3030), (3068, 48, 3067)]⟩,
  ⟨893, 846, 892, 86, [(852, 41, 851), (859, 43, 858), (891, 48, 890)]⟩,
  ⟨979, 943, 978, 86, [(947, 41, 946), (953, 43, 952), (977, 48, 976)]⟩,
  ⟨1167, 1054, 1166, 40, [(1059, 41, 1058), (1069, 43, 1068), (1084, 46, 1083), (1165, 48, 1164)]⟩,
  ⟨1245, 1194, 1244, 86, [(1199, 41, 1198), (1206, 43, 1205), (1243, 48, 1242)]⟩,
  ⟨1398, 1308, 1397, 86, [(1313, 41, 1312), (1329, 43, 1328), (1396, 48, 1395)]⟩,
  ⟨1532, 1462, 1531, 86, [(1467, 41, 1466), (1480, 43, 1479), (1530, 48, 1529)]⟩,
  ⟨1657, 1622, 1656, 86, [(1626, 41, 1625), (1632, 43, 1631), (1655, 48, 1654)]⟩,
  ⟨1798, 1766, 1797, 86, [(1771, 41, 1770), (1776, 43, 1775), (1796, 48, 1795)]⟩,
  ⟨1878, 1827, 1877, 86, [(1831, 41, 1830), (1843, 43, 1842), (1876, 48, 1875)]⟩,
  ⟨2103, 2049, 2102, 86, [(2054, 41, 2053), (2064, 43, 2063), (2101, 48, 2100)]⟩,
  ⟨2509, 2469, 2508, 86, [(2473, 41, 2472), (2480, 43, 2479), (2507, 48, 2506)]⟩,
  ⟨2555, 2523, 2554, 86, [(2528, 41, 2527), (2533, 43, 2532), (2553, 48, 2552)]⟩,
  ⟨2590, 2563, 2589, 86, [(2567, 41, 2566), (2572, 43, 2571), (2588, 48, 2587)]⟩,
  ⟨2655, 2628, 2654, 86, [(2632, 41, 2631), (2637, 43, 2636), (2653, 48, 2652)]⟩,
  ⟨2766, 2694, 2765, 40, [(2699, 41, 2698), (2708, 43, 2707), (2715, 46, 2714), (2764, 48, 2763)]⟩,
  ⟨2843, 2793, 2842, 86, [(2798, 41, 2797), (2808, 43, 2807), (2841, 48, 2840)]⟩,
  ⟨4512, 4496, 4511, 234, [(4502, 41, 4501), (4510, 48, 4509)]⟩,
  ⟨4578, 4542, 4577, 86, [(4546, 41, 4545), (4553, 43, 4552), (4576, 48, 4575)]⟩,
  ⟨4717, 4701, 4716, 86, [(4705, 41, 4704), (4709, 43, 4708), (4715, 48, 4714)]⟩,
  ⟨5017, 5001, 5016, 86, [(5005, 41, 5004), (5009, 43, 5008), (5015, 48, 5014)]⟩,
  ⟨5099, 5066, 5098, 86, [(5070, 41, 5069), (5076, 43, 5075), (5097, 48, 5096)]⟩,
  ⟨5608, 5544, 5607, 86, [(5549, 41, 5548), (5558, 43, 5557), (5606, 48, 5605)]⟩,
  ⟨5708, 5686, 5707, 86, [(5690, 41, 5689), (5694, 43, 5693), (5706, 48, 5705)]⟩,
  ⟨5992, 5976, 5991, 86, [(5980, 41, 5979), (5984, 43, 5983), (5990, 48, 5989)]⟩,
  ⟨6052, 6036, 6051, 86, [(6040, 41, 6039), (6044, 43, 6043), (6050, 48, 6049)]⟩,
  ⟨6225, 6209, 6224, 86, [(6213, 41, 6212), (6217, 43, 6216), (6223, 48, 6222)]⟩,
  ⟨6285, 6269, 6284, 86, [(6273, 41, 6272), (6277, 43, 6276), (6283, 48, 6282)]⟩,
  ⟨6600, 6584, 6599, 86, [(6588, 41, 6587), (6592, 43, 6591), (6598, 48, 6597)]⟩,
  ⟨6660, 6644, 6659, 86, [(6648, 41, 6647), (6652, 43, 6651), (6658, 48, 6657)]⟩,
  ⟨6989, 6945, 6988, 86, [(6949, 41, 6948), (6956, 43, 6955), (6987, 48, 6986)]⟩,
  ⟨7456, 7417, 7455, 86, [(7421, 41, 7420), (7429, 43, 7428), (7454, 48, 7453)]⟩,
  ⟨8391, 8356, 8390, 86, [(8360, 41, 8359), (8366, 43, 8365), (8389, 48, 8388)]⟩,
  ⟨8527, 8511, 8526, 86, [(8515, 41, 8514), (8519, 43, 8518), (8525, 48, 8524)]⟩,
  ⟨8585, 8569, 8584, 86, [(8573, 41, 8572), (8577, 43, 8576), (8583, 48, 8582)]⟩]

/-- The transcript has these openings, and each member has index zero. -/
def Interface.valid (step : Nat → Option (Nat × Nat)) (e : Interface) : Bool :=
  check step e.bound [e.root, e.block, 18] &&
  check step e.root (e.header :: e.members.map (·.1)).reverse &&
  e.members.all fun x => check step x.1 [x.2.2, x.2.1] && word x.2.1 2 == some 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem interfaces_checked :
    interfaces.all (·.valid (fun i => SetupData.steps.toList[i]?)) = true := by
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide

private theorem bounds : interfaces.map (·.bound) = reservedRoots ++ roots := by decide

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

/-- The bound root of each setup family opens to an interface root that lists
only members of index zero. -/
theorem zero_interface (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    {n : Nat} (mem : n ∈ reservedRoots ++ roots) :
    ∃ header block root, blocks log (arena n).toList = [header, block, root] ∧
      ZeroMembers log root := by
  rw [← bounds] at mem
  obtain ⟨e, listed, rfl⟩ := List.mem_map.mp mem
  have ok := List.all_eq_true.mp interfaces_checked e listed
  simp only [Interface.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨bound, root⟩, members⟩ := ok
  refine ⟨_, _, _, blocks_of_absorb good (path_logged replay bound), ?_⟩
  intro x hx
  have opened := path_logged replay root
  rw [List.reverse_reverse] at opened
  rw [blocks_of_absorb good opened, List.map_cons, List.tail_cons, List.map_map] at hx
  obtain ⟨m, among, rfl⟩ := List.mem_map.mp hx
  obtain ⟨member, zero⟩ := members m among
  obtain ⟨d, found, zero⟩ := Option.map_eq_some_iff.mp zero
  change ((blocks log (arena m.1).toList).headD []).getD 2 0 = 0
  rw [blocks_of_absorb good (path_logged replay member)]
  change (arena m.2.1).toList.getD 2 0 = 0
  rw [replay.literal _ _ found]
  exact zero

end VLean.EndToEnd.ReservedNames.Catalog

#print axioms VLean.EndToEnd.ReservedNames.Catalog.zero_interface
