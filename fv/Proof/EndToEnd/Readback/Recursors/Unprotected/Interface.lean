import Proof.EndToEnd.Readback.Pins

/-! The interface roots of the setup pins.

A pinned address is the address of a point or quotient declaration, or it
opens to the root of a block with one inductive type. Every member in the
interface root of such a block, its recursor included, has member index zero.
The table below adds the opening of each member digest to the paths of the
setup transcript that the reading of names uses. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb)
open K.Slot.Reserved (addressPin pinDigests_of_replay)
open private fetch flat from Proof.EndToEnd.Readback.Pins.Trace
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths

/-- The member digests of the six interface roots, with their preimages. -/
def memberPaths : List (Nat × List Nat) := [
  (520, [41, 519]), (529, [43, 528]), (537, [46, 536]), (610, [48, 609]),
  (635, [41, 634]), (639, [43, 638]), (643, [46, 642]), (665, [48, 664]),
  (7003, [41, 7002]), (7009, [43, 7008]), (7027, [48, 7026]),
  (2965, [41, 2964]), (2972, [43, 2971]), (2993, [48, 2992]),
  (726, [41, 725]), (735, [43, 734]), (746, [46, 745]), (834, [48, 833]),
  (3020, [41, 3019]), (3031, [43, 3030]), (3068, [48, 3067])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem members_checked : memberPaths.all
    (fun e => check (fun i => SetupData.steps.toList[i]?) e.1 e.2.reverse) = true := by
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide

/-- A word of a literal of the setup transcript. -/
def word (n k : Nat) : Option F := SetupData.literals[n]?.map (·.toList.getD k 0)

/-- The preimage of a member digest starts with member index zero. -/
def zeroIndex (n : Nat) : Bool := memberPaths.any fun e =>
  e.1 == n && match e.2 with
    | t :: _ => word t 2 == some 0
    | [] => false

/-- The interface root of these inputs lists only members of index zero. -/
def zeroRoot (n : Nat) : Bool := paths.any fun e => e.1 == n && match e.2 with
  | _ :: xs => xs.all fun x => (SetupData.literals[x]?).isNone && zeroIndex x
  | [] => false

/-- The node binds a block root to an interface root with one member index. -/
def boundNode (n : Nat) : Bool := paths.any fun e => e.1 == n && match e.2 with
  | [_, _, x] => (SetupData.literals[x]?).isNone && zeroRoot x
  | _ => false

/-- The node is not the address of a block member. -/
def otherNode (n : Nat) : Bool := paths.any fun e => e.1 == n && match e.2 with
  | t :: _ => (word t 0).any (· != 54)
  | [] => false

/-- The node is the address of a member of a block with one member index. -/
def memberNode (n : Nat) : Bool := paths.any fun e => e.1 == n && match e.2 with
  | [_, x] => (SetupData.literals[x]?).isNone && boundNode x
  | _ => false

/-- Every member listed under the interface root has member index zero. -/
def ZeroMembers (log : J0.Log) (root : J0.Digest) : Prop :=
  ∀ x ∈ (blocks log root).tail, ((blocks log x).headD []).getD 2 0 = 0

/-- The address does not open to a member of a block with a second member index. -/
def Single (log : J0.Log) (address : J0.Digest) : Prop :=
  ((blocks log address).headD []).headD 0 ≠ 54 ∨
    ∃ header bound header' block root, blocks log address = [header, bound] ∧
      blocks log bound = [header', block, root] ∧ ZeroMembers log root

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

private theorem payload_node {n : Nat} (free : (SetupData.literals[n]?).isNone = true) :
    payload arena n = (arena n).toList := by
  rw [payload, Option.isNone_iff_eq_none.mp free]
  rfl

private theorem payload_word {n k : Nat} {w : F} (known : word n k = some w) :
    (payload arena n).getD k 0 = w := by
  obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp known
  rw [payload, found]
  rfl

section Replay
variable (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
include replay good

private theorem read_member {n : Nat} {xs : List Nat} (mem : (n, xs) ∈ memberPaths) :
    blocks log (arena n).toList = xs.map (payload arena) := by
  have opening := path_logged replay (List.all_eq_true.mp members_checked (n, xs) mem)
  rw [List.reverse_reverse] at opening
  rw [blocks_of_absorb good opening]
  apply List.map_congr_left
  intro i _
  unfold payload
  cases h : SetupData.literals[i]? with
  | none => rfl
  | some d => rw [replay.literal _ _ h]; rfl

private theorem zero_index {n : Nat} (ok : zeroIndex n = true) :
    ((blocks log (arena n).toList).headD []).getD 2 0 = 0 := by
  simp only [zeroIndex, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨m, xs⟩, mem, rfl, ok⟩ := ok
  rw [read_member replay good mem]
  dsimp only at ok
  split at ok
  · exact payload_word (beq_iff_eq.mp ok)
  · contradiction

private theorem zero_root {n : Nat} (ok : zeroRoot n = true) :
    ZeroMembers log (arena n).toList := by
  simp only [zeroRoot, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨m, xs⟩, mem, rfl, ok⟩ := ok
  intro x hx
  rw [read_path replay good _ _ mem] at hx
  dsimp only at ok
  split at ok
  · obtain ⟨i, among, rfl⟩ := List.mem_map.mp hx
    obtain ⟨free, zero⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i among)
    rw [payload_node free]
    exact zero_index replay good zero
  · contradiction

private theorem single_of_other {n : Nat} (ok : otherNode n = true) :
    Single log (arena n).toList := by
  simp only [otherNode, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨m, xs⟩, mem, rfl, ok⟩ := ok
  dsimp only at ok
  split at ok
  · obtain ⟨w, known, ne⟩ := (Option.any_eq_true _ _).mp ok
    refine .inl ?_
    rw [read_path replay good _ _ mem, List.map_cons, List.headD_cons]
    intro bad
    have at_ := payload_word (arena := arena) known
    rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, ← List.headD_eq_head?_getD, bad] at at_
    exact bne_iff_ne.mp ne at_.symm
  · contradiction

private theorem bound_opens {n : Nat} (ok : boundNode n = true) :
    ∃ header block root, blocks log (arena n).toList = [header, block, root] ∧
      ZeroMembers log root := by
  simp only [boundNode, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨m, xs⟩, mem, rfl, ok⟩ := ok
  have opened := read_path replay good _ _ mem
  dsimp only at ok
  split at ok
  · obtain ⟨free, zero⟩ := Bool.and_eq_true_iff.mp ok
    simp only [List.map_cons, List.map_nil, payload_node free] at opened
    exact ⟨_, _, _, opened, zero_root replay good zero⟩
  · contradiction

private theorem single_of_member {n : Nat} (ok : memberNode n = true) :
    Single log (arena n).toList := by
  simp only [memberNode, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨m, xs⟩, mem, rfl, ok⟩ := ok
  have opened := read_path replay good _ _ mem
  dsimp only at ok
  split at ok
  · obtain ⟨free, inner⟩ := Bool.and_eq_true_iff.mp ok
    simp only [List.map_cons, List.map_nil, payload_node free] at opened
    obtain ⟨_, _, _, bound, zero⟩ := bound_opens replay good inner
    exact .inr ⟨_, _, _, _, _, opened, bound, zero⟩
  · contradiction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Every setup pin is a point or quotient address, or is in a block whose
interface root lists only members of index zero. -/
theorem address_single (i : Index) : Single log (addressPin params i) := by
  obtain ⟨_, a⟩ := pinDigests_of_replay replay i.isLt
  rw [a]
  clear a
  fin_cases i <;> first
    | exact single_of_other replay good (by decide)
    | exact single_of_member replay good (by decide)

end Replay
end VLean.EndToEnd.Pins

#print axioms VLean.EndToEnd.Pins.address_single
