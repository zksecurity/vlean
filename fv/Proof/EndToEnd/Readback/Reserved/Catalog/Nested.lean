import Proof.EndToEnd.Readback.Reserved.Catalog.Nested.Auxiliary
import Proof.EndToEnd.Readback.Reserved.Catalog.Nested.Interface

/-! No nested block has a constant under the bound root of a setup family.

The interface root of each setup family lists only members of index zero,
while an auxiliary recursor has a positive index. The result does not depend
on the assignment of slots and names to addresses. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Core.Families
open Core.Families.Nested (PublicBlock)
open K.History (Assignment Batch)

variable {key : OracleCircuit} {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  {ids : Assignment} {b : Batch key params log} {p : PublicBlock}

theorem no_nested (replay : K.ExportCore.SetupReplay arena params log)
    (setup : K.History.Setup params log) (placed : K.History.Reuse.Placed b ids p)
    (nested : p.auxiliary ≠ []) {x : Constant} (mem : x ∈ p.constants)
    {n : Nat} (root : n ∈ reservedRoots ++ roots)
    (under : K.History.Reuse.UnderRoot log (arena n).toList (ids.address x.index)) : False := by
  obtain ⟨_, _, _, opened, zeros⟩ := zero_interface replay setup.good root
  exact nested (placed.shape.auxiliary_nil setup.good setup.functional mem under opened zeros)

end VLean.EndToEnd.ReservedNames.Catalog

#print axioms VLean.EndToEnd.ReservedNames.Catalog.no_nested
