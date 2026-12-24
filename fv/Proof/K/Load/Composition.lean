import Proof.K.Generated
import Init.Data.Range.Lemmas

set_option autoImplicit false

namespace VLean.K
open Swirl

private def collectStep (data : Array (Array String)) (slots : Nat → Array SetupSlot)
    (i : Nat) (airs : Array Air) : Option (ForInStep (Array Air)) := do
  let chunks ← data[i]?
  let air ← decodeAir chunks (slots i)
  guard (air.id == i)
  return .yield (airs.push air)

private theorem collect_length (data : Array (Array String)) (slots : Nat → Array SetupSlot)
    (indices : List Nat) (airs : Array Air)
    (valid : ∀ i ∈ indices, ∃ chunks air, data[i]? = some chunks ∧
      decodeAir chunks (slots i) = some air ∧ air.id = i) :
    ∃ out : Array Air, forIn indices airs (collectStep data slots) = some out ∧
      out.size = airs.size + indices.length := by
  induction indices generalizing airs with
  | nil => exact ⟨airs, rfl, by simp⟩
  | cons i indices ih =>
    obtain ⟨chunks, air, hchunks, hair, hid⟩ := valid i (by simp)
    have hstep : collectStep data slots i airs = some (.yield (airs.push air)) := by
      simp [collectStep, hchunks, hair, hid, guard]
    obtain ⟨out, hout, hsize⟩ := ih (airs.push air)
      (fun j hj => valid j (List.mem_cons_of_mem _ hj))
    refine ⟨out, ?_, ?_⟩
    · simpa [List.forIn_cons, hstep] using hout
    · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsize

/-- Each AIR must decode and carry its original index. A successful traversal
then returns exactly as many AIRs as the input contains. -/
theorem decodeAirs_length (data : Array (Array String)) (slots : Nat → Array SetupSlot)
    (valid : ∀ i < data.size, ∃ chunks air, data[i]? = some chunks ∧
      decodeAir chunks (slots i) = some air ∧ air.id = i) :
    ∃ airs, decodeAirs data slots = some airs ∧ airs.length = data.size := by
  obtain ⟨out, hout, hsize⟩ := collect_length data slots (List.range' 0 data.size) #[]
    (fun i hi => valid i (by simpa using List.mem_range'.mp hi))
  refine ⟨out.toList, ?_, by simpa using hsize⟩
  unfold decodeAirs
  change (forIn [:data.size] #[] (collectStep data slots) >>= _) = some out.toList
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  rw [hout]
  rfl

end VLean.K
