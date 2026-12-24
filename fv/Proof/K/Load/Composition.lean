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

private theorem validAir_of_filter (data : Array (Array String)) (slots : Nat → Array SetupSlot)
    (i : Nat) (hi : i < data.size)
    (valid : ((decodeAir data[i]! (slots i)).filter (fun air => air.id == i)).isSome = true) :
    ∃ chunks air, data[i]? = some chunks ∧
      decodeAir chunks (slots i) = some air ∧ air.id = i := by
  obtain ⟨air, hair⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨hdecode, hid⟩ := Option.filter_eq_some_iff.mp hair
  refine ⟨data[i]!, air, ?_, hdecode, beq_iff_eq.mp hid⟩
  rw [getElem?_pos data i hi, getElem!_pos data i hi]

namespace Generated

/-- The array supplied by the production circuit loader, in VK order. -/
def encodedAirs : Array (Array String) :=
  data0 ++ data1 ++ data2 ++ data3 ++ data4 ++ data5 ++ data6 ++ data7 ++
    data8 ++ data9 ++ data10 ++ data11 ++ data12 ++ data13 ++ data14 ++ data15

/-- A local success check for every encoded AIR discharges all failure
conditions of the production circuit loader. -/
theorem decodeCircuit_isSome_of_each (slots : Nat → Array SetupSlot)
    (valid : ∀ i < encodedAirs.size,
      ((decodeAir encodedAirs[i]! (slots i)).filter (fun air => air.id == i)).isSome = true) :
    (decodeCircuit slots).isSome = true := by
  obtain ⟨airs, hdecode, hlength⟩ := decodeAirs_length encodedAirs slots
    (fun i hi => validAir_of_filter encodedAirs slots i hi (valid i hi))
  have hsize : encodedAirs.size = providerAir := by decide +kernel
  unfold decodeCircuit
  change (do
    let airs ← decodeAirs encodedAirs slots
    guard (airs.length == providerAir)
    return ({ circuit := ⟨shapes, airs, 4, 24, 2048, limits⟩
              compressBus := compressBus
              stockLimit := 16777216 } : OracleCircuit)).isSome = true
  rw [hdecode]
  simp only [Bind.bind, Option.bind_some, guard, hlength, hsize, beq_self_eq_true]
  rfl

end Generated

#print axioms decodeAirs_length
#print axioms Generated.decodeCircuit_isSome_of_each

end VLean.K
