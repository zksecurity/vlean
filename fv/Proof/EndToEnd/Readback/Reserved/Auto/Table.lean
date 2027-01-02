import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Wrappers.Definitions
import Proof.K.Slot.FamilyIds.Address

/-! The setup rows behind `autoParam` and its `Lean.Syntax`.

`autoTable` lists the preimages of the declaration of `autoParam`, of the
address of `Lean.Syntax` (node 9640) under its bound root (node 9639), and of
the interfaces of the inductive type, of `missing` and of the first recursor.
The rows are checked against the generated steps. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb)
open K.Slot.Reserved (addressPin pinDigests_of_replay)
open K.Slot.FamilyIds (Exposes)
open Core.Admission (Point)
open K.Point (Binding)
open private flat from Proof.EndToEnd.Readback.Pins.Trace
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths

def autoTable : Table := [
  (505, [38]),
  (526, [45]),
  (528, [6, 526, 505]),
  (544, [50]),
  (545, [5, 544]),
  (565, [56]),
  (9248, [35, 9247]),
  (9253, [443, 8783, 500]),
  (9254, [41, 9253]),
  (9257, [44, 8788, 528]),
  (9258, [43, 9257]),
  (9267, [46, 9266]),
  (9272, [423, 9271]),
  (9281, [444, 9280]),
  (9482, [445, 9284, 9370, 9391, 9442, 9456, 9481]),
  (9483, [48, 9482]),
  (9544, [449, 9543]),
  (9637, [453, 9636]),
  (9638, [442, 9254, 9258, 9267, 9272, 9281, 9483, 9544, 9637]),
  (9639, [18, 9248, 9638]),
  (9640, [15, 9639]),
  (9642, [6, 9640, 505]),
  (9644, [9, 9642, 545]),
  (9645, [9, 545, 9644]),
  (9648, [8, 9642, 565]),
  (9649, [8, 545, 9648]),
  (9650, [97, 8777, 9645, 9649])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem autoTable_checked : checkTable autoTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def autoParamIndex : Index := ⟨33, by decide⟩

theorem autoParam_label : label autoParamIndex = .str .anonymous "autoParam" := by decide

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
include replay good

local notation "sortU" => VLean.Expr.sort (VLean.Level.param 0)

/-- `autoParam : (α : Sort u) → Lean.Syntax → Sort u := fun α _ => α`. The
constant in the second binder is the slot of node 9640. -/
theorem autoParam_definition {slot : J0.Digest → Nat} {q : Point}
    (binding : Binding log (Judgment.references log slot) (addressPin params autoParamIndex) q) :
    q.universes = 1 ∧
      q.type = .pi sortU (.pi (.const (slot (arena 9640).toList) []) sortU) ∧
      q.value = .definition (.lam sortU (.lam (.const (slot (arena 9640).toList) []) (.bvar 1))) := by
  rw [(pinDigests_of_replay replay autoParamIndex.isLt).2] at binding
  exact (Traced.of_check replay good autoTable_checked).definition replay good (n := 9650)
    (fuel := 5) binding rfl rfl rfl rfl

/-- A row of the table whose first block is a known literal. -/
private theorem auto_row (n : Nat) {h : Nat} {v : Vector F 8} {xs : List Nat}
    (found : autoTable.lookup n = some (h :: xs)) (head : SetupData.literals[h]? = some v) :
    blocks log (arena n).toList = v.toList :: xs.map fun i => (arena i).toList := by
  rw [Traced.of_check replay good autoTable_checked n _ found, List.map_cons,
    replay.literal h v head]

theorem syntax_address :
    blocks log (arena 9640).toList = [address![54, 0, 0, 0], (arena 9639).toList] :=
  auto_row replay good 9640 rfl rfl

omit good in
/-- The logged hash of this address. -/
theorem syntax_absorb :
    Absorb log J0.zero [address![54, 0, 0, 0], (arena 9639).toList] (arena 9640).toList := by
  have opening := path_logged replay
    (List.all_eq_true.mp autoTable_checked (9640, [15, 9639]) (by decide))
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, replay.literal 15 _ rfl] at opening
  exact opening

theorem syntax_bound :
    blocks log (arena 9639).toList =
      [[58, 0, 0, 0, 0, 0, 0, 0], (arena 9248).toList, (arena 9638).toList] :=
  auto_row replay good 9639 rfl rfl

/-- One member, without parameters and universes. -/
theorem syntax_root :
    blocks log (arena 9248).toList = [[52, 0, 0, 1, 0, 0, 0, 0], (arena 9247).toList] :=
  auto_row replay good 9248 rfl rfl

/-- No indices, four constructors, recursive. -/
theorem syntax_info :
    blocks log (arena 9253).toList =
      [[68, 0, 0, 0, 4, 1, 0, 0], (arena 8783).toList, (arena 500).toList] :=
  auto_row replay good 9253 rfl rfl

/-- No parameters and no fields. The type is node 528. -/
theorem missing_info :
    blocks log (arena 9257).toList =
      [[69, 0, 0, 0, 0, 0, 0, 0], (arena 8788).toList, (arena 528).toList] :=
  auto_row replay good 9257 rfl rfl

/-- Three motives and seven minor premises. -/
theorem recursor_info :
    ∃ rest, blocks log (arena 9482).toList = [70, 1, 0, 0, 3, 7, 0, 4] :: rest :=
  ⟨_, auto_row replay good 9482 rfl rfl⟩

/-- The type of `missing` relative to the block: the member with coordinates zero. -/
theorem missing_type :
    blocks log (arena 528).toList =
      [[18, 0, 0, 0, 0, 0, 0, 0], (arena 526).toList, (arena 505).toList] :=
  auto_row replay good 528 rfl rfl

theorem missing_reference :
    blocks log (arena 526).toList = [[60, 0, 0, 0, 0, 0, 0, 0]] :=
  auto_row replay good 526 rfl rfl

theorem missing_levels : LevelHash.readLevels log (arena 505).toList = [] :=
  levelsAt_reads replay (Traced.of_check replay good autoTable_checked) (k := 0) rfl

/-- An interface under the bound root of `Lean.Syntax` is one of the eight
listed ones, with the coordinates of the address. -/
private theorem exposed_item {address info : J0.Digest} {role i j : F}
    (opened : blocks log address = [address![54, role, i, j], (arena 9639).toList])
    (exposed : Exposes log address info) :
    ∃ n ∈ [9254, 9258, 9267, 9272, 9281, 9483, 9544, 9637],
      blocks log (arena n).toList = [[59, role, i, j, 0, 0, 0, 0], info] := by
  obtain ⟨at_, block, interfaces, bound, total, last, items, addr, root, fold, x, mem, rfl, rfl⟩ :=
    exposed
  have eq := (blocks_of_absorb good addr).symm.trans opened
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨⟨r, a, b⟩, rfl⟩ := eq
  have eq := (blocks_of_absorb good root).symm.trans (syntax_bound replay good)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨_, rfl⟩ := eq
  have eq := (blocks_of_absorb good fold.chain).symm.trans (auto_row replay good 9638 rfl rfl)
  have among := List.mem_map_of_mem (f := Slot.FamilyIds.Item.digest) mem
  rw [(List.cons.inj eq).2] at among
  obtain ⟨n, listed, same⟩ := List.mem_map.mp among
  refine ⟨n, listed, ?_⟩
  rw [same, blocks_of_absorb good (fold.opens x mem), r, a, b]

/-- The interface of each of the three members that matter here. -/
theorem auto_exposed {address info : J0.Digest} {role i j : F}
    (opened : blocks log address = [address![54, role, i, j], (arena 9639).toList])
    (exposed : Exposes log address info) :
    (role = 0 → i = 0 → j = 0 → info = (arena 9253).toList) ∧
    (role = 1 → i = 0 → j = 0 → info = (arena 9257).toList) ∧
    (role = 2 → i = 0 → j = 0 → info = (arena 9482).toList) := by
  obtain ⟨n, listed, eq⟩ := exposed_item replay good opened exposed
  have r1 := auto_row replay good 9254 rfl rfl
  have r2 := auto_row replay good 9258 rfl rfl
  have r3 := auto_row replay good 9267 rfl rfl
  have r4 := auto_row replay good 9272 rfl rfl
  have r5 := auto_row replay good 9281 rfl rfl
  have r6 := auto_row replay good 9483 rfl rfl
  have r7 := auto_row replay good 9544 rfl rfl
  have r8 := auto_row replay good 9637 rfl rfl
  have finish : ∀ {v : Vector F 8} {m : Nat},
      blocks log (arena n).toList = [v.toList, (arena m).toList] →
      [59, role, i, j, 0, 0, 0, 0] = v.toList ∧ info = (arena m).toList := by
    intro v m row
    have same := eq.symm.trans row
    simp only [List.cons.injEq, and_true] at same
    exact ⟨by simpa using same.1, same.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h, rfl⟩ := finish r1
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩ <;> rintro rfl rfl rfl <;> exact absurd h (by decide)
  · obtain ⟨h, rfl⟩ := finish r2
    refine ⟨?_, fun _ _ _ => rfl, ?_⟩ <;> rintro rfl rfl rfl <;> exact absurd h (by decide)
  · obtain ⟨h, rfl⟩ := finish r3
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl rfl <;> exact absurd h (by decide)
  · obtain ⟨h, rfl⟩ := finish r4
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl rfl <;> exact absurd h (by decide)
  · obtain ⟨h, rfl⟩ := finish r5
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl rfl <;> exact absurd h (by decide)
  · obtain ⟨h, rfl⟩ := finish r6
    refine ⟨?_, ?_, fun _ _ _ => rfl⟩ <;> rintro rfl rfl rfl <;> exact absurd h (by decide)
  · obtain ⟨h, rfl⟩ := finish r7
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl rfl <;> exact absurd h (by decide)
  · obtain ⟨h, rfl⟩ := finish r8
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl rfl <;> exact absurd h (by decide)

end VLean.EndToEnd.Pins
