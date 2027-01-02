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
  ⟨613, 514, 612, 40, [(521, 41, 520), (530, 43, 529), (538, 46, 537), (611, 48, 610)]⟩,
  ⟨668, 631, 667, 40, [(636, 41, 635), (640, 43, 639), (644, 46, 643), (666, 48, 665)]⟩,
  ⟨7030, 7000, 7029, 86, [(7004, 41, 7003), (7010, 43, 7009), (7028, 48, 7027)]⟩,
  ⟨2996, 2962, 2995, 86, [(2966, 41, 2965), (2973, 43, 2972), (2994, 48, 2993)]⟩,
  ⟨837, 722, 836, 40, [(727, 41, 726), (736, 43, 735), (747, 46, 746), (835, 48, 834)]⟩,
  ⟨3071, 3016, 3070, 86, [(3021, 41, 3020), (3032, 43, 3031), (3069, 48, 3068)]⟩,
  ⟨894, 847, 893, 86, [(853, 41, 852), (860, 43, 859), (892, 48, 891)]⟩,
  ⟨980, 944, 979, 86, [(948, 41, 947), (954, 43, 953), (978, 48, 977)]⟩,
  ⟨1168, 1055, 1167, 40, [(1060, 41, 1059), (1070, 43, 1069), (1085, 46, 1084), (1166, 48, 1165)]⟩,
  ⟨1246, 1195, 1245, 86, [(1200, 41, 1199), (1207, 43, 1206), (1244, 48, 1243)]⟩,
  ⟨1399, 1309, 1398, 86, [(1314, 41, 1313), (1330, 43, 1329), (1397, 48, 1396)]⟩,
  ⟨1533, 1463, 1532, 86, [(1468, 41, 1467), (1481, 43, 1480), (1531, 48, 1530)]⟩,
  ⟨1658, 1623, 1657, 86, [(1627, 41, 1626), (1633, 43, 1632), (1656, 48, 1655)]⟩,
  ⟨1799, 1767, 1798, 86, [(1772, 41, 1771), (1777, 43, 1776), (1797, 48, 1796)]⟩,
  ⟨1879, 1828, 1878, 86, [(1832, 41, 1831), (1844, 43, 1843), (1877, 48, 1876)]⟩,
  ⟨2104, 2050, 2103, 86, [(2055, 41, 2054), (2065, 43, 2064), (2102, 48, 2101)]⟩,
  ⟨2510, 2470, 2509, 86, [(2474, 41, 2473), (2481, 43, 2480), (2508, 48, 2507)]⟩,
  ⟨2556, 2524, 2555, 86, [(2529, 41, 2528), (2534, 43, 2533), (2554, 48, 2553)]⟩,
  ⟨2591, 2564, 2590, 86, [(2568, 41, 2567), (2573, 43, 2572), (2589, 48, 2588)]⟩,
  ⟨2656, 2629, 2655, 86, [(2633, 41, 2632), (2638, 43, 2637), (2654, 48, 2653)]⟩,
  ⟨2767, 2695, 2766, 40, [(2700, 41, 2699), (2709, 43, 2708), (2716, 46, 2715), (2765, 48, 2764)]⟩,
  ⟨2844, 2794, 2843, 86, [(2799, 41, 2798), (2809, 43, 2808), (2842, 48, 2841)]⟩,
  ⟨4513, 4497, 4512, 235, [(4503, 41, 4502), (4511, 48, 4510)]⟩,
  ⟨4579, 4543, 4578, 86, [(4547, 41, 4546), (4554, 43, 4553), (4577, 48, 4576)]⟩,
  ⟨4718, 4702, 4717, 86, [(4706, 41, 4705), (4710, 43, 4709), (4716, 48, 4715)]⟩,
  ⟨5018, 5002, 5017, 86, [(5006, 41, 5005), (5010, 43, 5009), (5016, 48, 5015)]⟩,
  ⟨5100, 5067, 5099, 86, [(5071, 41, 5070), (5077, 43, 5076), (5098, 48, 5097)]⟩,
  ⟨5609, 5545, 5608, 86, [(5550, 41, 5549), (5559, 43, 5558), (5607, 48, 5606)]⟩,
  ⟨5709, 5687, 5708, 86, [(5691, 41, 5690), (5695, 43, 5694), (5707, 48, 5706)]⟩,
  ⟨5993, 5977, 5992, 86, [(5981, 41, 5980), (5985, 43, 5984), (5991, 48, 5990)]⟩,
  ⟨6053, 6037, 6052, 86, [(6041, 41, 6040), (6045, 43, 6044), (6051, 48, 6050)]⟩,
  ⟨6226, 6210, 6225, 86, [(6214, 41, 6213), (6218, 43, 6217), (6224, 48, 6223)]⟩,
  ⟨6286, 6270, 6285, 86, [(6274, 41, 6273), (6278, 43, 6277), (6284, 48, 6283)]⟩,
  ⟨6601, 6585, 6600, 86, [(6589, 41, 6588), (6593, 43, 6592), (6599, 48, 6598)]⟩,
  ⟨6661, 6645, 6660, 86, [(6649, 41, 6648), (6653, 43, 6652), (6659, 48, 6658)]⟩,
  ⟨6990, 6946, 6989, 86, [(6950, 41, 6949), (6957, 43, 6956), (6988, 48, 6987)]⟩,
  ⟨7457, 7418, 7456, 86, [(7422, 41, 7421), (7430, 43, 7429), (7455, 48, 7454)]⟩,
  ⟨8392, 8357, 8391, 86, [(8361, 41, 8360), (8367, 43, 8366), (8390, 48, 8389)]⟩,
  ⟨8528, 8512, 8527, 86, [(8516, 41, 8515), (8520, 43, 8519), (8526, 48, 8525)]⟩,
  ⟨8586, 8570, 8585, 86, [(8574, 41, 8573), (8578, 43, 8577), (8584, 48, 8583)]⟩]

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
