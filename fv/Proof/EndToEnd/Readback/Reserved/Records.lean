import Proof.EndToEnd.Readback.Reserved.Records.Families

/-! The setup transcript commits to the reserved record of each of the six
families `Nat`, `Bool`, `String`, `Char`, `List` and `Eq`. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl K
open K.History (Assignment)

theorem described_of_setup {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    {ids : Assignment} (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (labels : Labels arena ids) {n : Nat} (root : n ∈ reservedRoots) :
    described log ids (arena n).toList := by
  simp only [reservedRoots, List.mem_cons, List.not_mem_nil, or_false] at root
  rcases root with rfl | rfl | rfl | rfl | rfl | rfl
  · exact nat_described replay good labels
  · exact bool_described replay good labels
  · exact string_described replay good labels
  · exact char_described replay good labels
  · exact list_described replay good labels
  · exact eq_described replay good labels

end VLean.EndToEnd.ReservedNames
