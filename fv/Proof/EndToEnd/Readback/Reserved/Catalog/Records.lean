import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Heterogeneous
import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Homogeneous
import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Logic
import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Data

/-! The setup transcript commits to the reserved record of each of the 34
families of the catalog. Five constructors have no address node in the setup
program. For these the caller supplies the digest of the address. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K
open K.History (Assignment)

theorem described_of_setup {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    {ids : Assignment} (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (named : Named arena log ids) {n : Nat} (root : n ∈ roots)
    (present : ∀ j name, (n, j, name) ∈ children → ∃ d, Child arena log n j d) :
    described log ids (arena n).toList := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at root
  rcases root with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact array_family.described dataTable_checked replay good named present
  · exact lt_family.described homogeneousTable_checked replay good named present
  · exact natLe_family.described logicTable_checked replay good named present
  · exact fin_family.described dataTable_checked replay good named present
  · exact hPow_family.described heterogeneousTable_checked replay good named present
  · exact pow_family.described homogeneousTable_checked replay good named present
  · exact natPow_family.described homogeneousTable_checked replay good named present
  · exact pUnit_family.described dataTable_checked replay good named present
  · exact pProd_family.described dataTable_checked replay good named present
  · exact ofNat_family.described homogeneousTable_checked replay good named present
  · exact bitVec_family.described dataTable_checked replay good named present
  · exact uInt8_family.described dataTable_checked replay good named present
  · exact byteArray_family.described dataTable_checked replay good named present
  · exact uInt32_family.described dataTable_checked replay good named present
  · exact or_family.described logicTable_checked replay good named present
  · exact and_family.described logicTable_checked replay good named present
  · exact false_family.described logicTable_checked replay good named present
  · exact decidable_family.described logicTable_checked replay good named present
  · exact le_family.described homogeneousTable_checked replay good named present
  · exact hMod_family.described heterogeneousTable_checked replay good named present
  · exact mod_family.described homogeneousTable_checked replay good named present
  · exact hEq_family.described logicTable_checked replay good named present
  · exact true_family.described logicTable_checked replay good named present
  · exact hSub_family.described heterogeneousTable_checked replay good named present
  · exact sub_family.described homogeneousTable_checked replay good named present
  · exact hAdd_family.described heterogeneousTable_checked replay good named present
  · exact add_family.described homogeneousTable_checked replay good named present
  · exact hDiv_family.described heterogeneousTable_checked replay good named present
  · exact div_family.described homogeneousTable_checked replay good named present
  · exact byteArrayIsValidUTF8_family.described logicTable_checked replay good named present
  · exact pSigma_family.described dataTable_checked replay good named present
  · exact bEq_family.described homogeneousTable_checked replay good named present
  · exact hMul_family.described heterogeneousTable_checked replay good named present
  · exact mul_family.described homogeneousTable_checked replay good named present

end VLean.EndToEnd.ReservedNames.Catalog
