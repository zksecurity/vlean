import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Wrappers
import Proof.EndToEnd.Readback.Wrappers.SetupModel

/-! The premises of the wrapper theorems are satisfiable.

`SetupModel` supplies a setup. For every setup, `wrapper_exists` binds a point to each of the four pinned
addresses. `swapped_name` shows that the check is not trivially true: the
declaration committed for `optParam` is rejected under the name `eagerReduce`. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K Core.Admission
open K.History (Assignment)
open K.Slot.Reserved (addressPin pinDigests_of_replay)
open K.Point (Binding)
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths

/-! ### The bound points -/

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ids : Assignment}
  {table : Table}

/-- The converse of `Traced.definition`: a definition node binds the decoded point. -/
theorem definition_binding (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (checked : checkTable table = true) (slot : J0.Digest → Nat) (name : ConLeche.Name)
    {n h l t b fuel : Nat} {arity : F} {type body : VLean.Expr}
    (found : table.lookup n = some [h, l, t, b])
    (head : SetupData.literals[h]? = some #address![49, arity, 0, 0])
    (typeAt : exprAt (fun i => slot (arena i).toList) table fuel t = some type)
    (bodyAt : exprAt (fun i => slot (arena i).toList) table fuel b = some body) :
    Binding log (Judgment.references log slot) (arena n).toList
      ⟨slot (arena n).toList, name, arity.val, type, .definition body⟩ := by
  have traced := Traced.of_check replay good checked
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  have opening := path_logged replay
    (List.all_eq_true.mp checked (n, [h, l, t, b]) (by rw [eq]; simp))
  rw [List.reverse_reverse] at opening
  refine ⟨rfl, arity, (arena l).toList, (arena t).toList, [(arena b).toList], ?_, rfl,
    (exprAt_reads replay traced typeAt).eq.symm, ?_⟩
  · simp only [List.map_cons, List.map_nil, replay.literal h _ head] at opening
    exact opening
  · exact congrArg (fun e => [e]) (exprAt_reads replay traced bodyAt).eq.symm

/-- Every setup binds a correctly named point to each of the four pins. -/
theorem wrapper_exists (setup : K.History.Setup params log) (ids : Assignment) :
    ∀ i ∈ wrappers, ∃ q : Point,
      Binding log (Judgment.references log ids.slot) (addressPin params i) q ∧
        q.name = ids.name (ids.slot (addressPin params i)) := by
  obtain ⟨_, replay⟩ := setup.replay
  have good := setup.good
  intro i mem
  rw [(pinDigests_of_replay replay i.isLt).2]
  simp only [wrappers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨_, definition_binding replay good wrapperTable_checked ids.slot _ (n := 7394) (arity := 1)
      (fuel := 4) rfl rfl rfl rfl, rfl⟩
  · exact ⟨_, definition_binding replay good wrapperTable_checked ids.slot _ (n := 8774) (arity := 1)
      (fuel := 4) rfl rfl rfl rfl, rfl⟩
  · exact ⟨_, definition_binding replay good wrapperTable_checked ids.slot _ (n := 1266) (arity := 1)
      (fuel := 4) rfl rfl rfl rfl, rfl⟩
  · exact ⟨_, definition_binding replay good wrapperTable_checked ids.slot _ (n := 9656) (arity := 1)
      (fuel := 4) rfl rfl rfl rfl, rfl⟩

/-- All premises of `wrapper_matches` hold together, for each of the four pins. -/
theorem wrapper_premises : ∃ (params : Array F) (log : J0.Log) (ids : Assignment),
    K.History.Setup params log ∧ Named params ids ∧ ∀ i ∈ wrappers, ∃ q : Point,
      Binding log (Judgment.references log ids.slot) (addressPin params i) q ∧
        q.name = ids.name (ids.slot (addressPin params i)) := by
  obtain ⟨params, log, setup⟩ := setup_exists
  obtain ⟨ids, _, _, named⟩ := assign setup fun _ _ => True
  exact ⟨params, log, ids, setup, named, wrapper_exists setup ids⟩

/-! ### Rejected variants -/

/-- The declaration committed for `optParam` does not pass as `eagerReduce`. -/
theorem swapped_name (setup : K.History.Setup params log) {q : Point} {slot : J0.Digest → Nat}
    (binding : Binding log (Judgment.references log slot) (addressPin params optParamIndex) q)
    (name : q.name = label eagerReduceIndex) (ds : List Declaration) :
    Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) q = false := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨index, n, universes, type, value⟩ := q
  obtain ⟨rfl, rfl, rfl⟩ := optParam_definition replay setup.good binding
  cases name
  rfl

set_option maxRecDepth 10000 in
/-- A changed body reference in the row of `optParam` is not a row of the setup. -/
theorem changed_row : checkTable [(8774, [97, 8767, 8770, 8772])] = false := by
  rw [checkTable, SetupData.steps, Array.toList_flatten]
  decide +kernel

end VLean.EndToEnd.Pins
