import Proof.EndToEnd.Readback.Wrappers.Points
import Proof.EndToEnd.Readback.Pins

/-! The bodies of the four plain wrappers in the setup transcript.

`wrapperTable` lists the preimages of the four declaration nodes and of every
level and term node below them. The rows are checked against the generated
steps, and the types and bodies are decoded from the checked rows. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Slot.Reserved (addressPin pinDigests_of_replay)
open Core.Admission (Point)
open K.Point (Binding)
open private flat from Proof.EndToEnd.Readback.Pins.Trace

/-- The four rows with header 97 are, in order, `outParam`, `eagerReduce`,
`optParam` and `semiOutParam`. The last one shares its terms with `outParam`. -/
def wrapperTable : Table := [
  (544, [50]),
  (545, [5, 544]),
  (548, [51]),
  (565, [56]),
  (1262, [9, 545, 545]),
  (1265, [8, 545, 548]),
  (1266, [97, 1259, 1262, 1265]),
  (7389, [9, 548, 565]),
  (7390, [9, 545, 7389]),
  (7392, [8, 548, 548]),
  (7393, [8, 545, 7392]),
  (7394, [97, 7387, 7390, 7393]),
  (8769, [9, 548, 545]),
  (8770, [9, 545, 8769]),
  (8772, [8, 548, 565]),
  (8773, [8, 545, 8772]),
  (8774, [97, 8767, 8770, 8773]),
  (9656, [97, 9653, 1262, 1265])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem wrapperTable_checked : checkTable wrapperTable = true := by
  rw [checkTable, SetupData.steps, Array.toList_flatten, flat]
  decide

def eagerReduceIndex : Index := ⟨12, by decide⟩
def optParamIndex : Index := ⟨32, by decide⟩
def outParamIndex : Index := ⟨34, by decide⟩
def semiOutParamIndex : Index := ⟨35, by decide⟩

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  {slot : J0.Digest → Nat} {q : Point}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)

local notation "sortU" => VLean.Expr.sort (VLean.Level.param 0)

include replay good

/-- `optParam : (α : Sort u) → α → Sort u := fun α _ => α` -/
theorem optParam_definition
    (binding : Binding log (Judgment.references log slot) (addressPin params optParamIndex) q) :
    q.universes = 1 ∧ q.type = .pi sortU (.pi (.bvar 0) sortU) ∧
      q.value = .definition (.lam sortU (.lam (.bvar 0) (.bvar 1))) := by
  rw [(pinDigests_of_replay replay optParamIndex.isLt).2] at binding
  exact (Traced.of_check replay good wrapperTable_checked).definition replay good (n := 8774)
    (fuel := 4) binding rfl rfl rfl rfl

/-- `outParam : Sort u → Sort u := fun α => α` -/
theorem outParam_definition
    (binding : Binding log (Judgment.references log slot) (addressPin params outParamIndex) q) :
    q.universes = 1 ∧ q.type = .pi sortU sortU ∧
      q.value = .definition (.lam sortU (.bvar 0)) := by
  rw [(pinDigests_of_replay replay outParamIndex.isLt).2] at binding
  exact (Traced.of_check replay good wrapperTable_checked).definition replay good (n := 1266)
    (fuel := 4) binding rfl rfl rfl rfl

/-- `semiOutParam : Sort u → Sort u := fun α => α` -/
theorem semiOutParam_definition
    (binding : Binding log (Judgment.references log slot) (addressPin params semiOutParamIndex) q) :
    q.universes = 1 ∧ q.type = .pi sortU sortU ∧
      q.value = .definition (.lam sortU (.bvar 0)) := by
  rw [(pinDigests_of_replay replay semiOutParamIndex.isLt).2] at binding
  exact (Traced.of_check replay good wrapperTable_checked).definition replay good (n := 9656)
    (fuel := 4) binding rfl rfl rfl rfl

/-- `eagerReduce : (α : Sort u) → α → α := fun _ a => a` -/
theorem eagerReduce_definition
    (binding : Binding log (Judgment.references log slot) (addressPin params eagerReduceIndex) q) :
    q.universes = 1 ∧ q.type = .pi sortU (.pi (.bvar 0) (.bvar 1)) ∧
      q.value = .definition (.lam sortU (.lam (.bvar 0) (.bvar 0))) := by
  rw [(pinDigests_of_replay replay eagerReduceIndex.isLt).2] at binding
  exact (Traced.of_check replay good wrapperTable_checked).definition replay good (n := 7394)
    (fuel := 4) binding rfl rfl rfl rfl

end VLean.EndToEnd.Pins
