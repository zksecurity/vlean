import Proof.EndToEnd.Readback.Reserved.Catalog
import Proof.EndToEnd.Readback.Reserved.Catalog.Children.Count
import Proof.EndToEnd.Readback.Reserved.Catalog.Nested.Auxiliary

/-! A block under a setup root has every listed constructor of that root.

The bound root of any constant is that of the first former. The interface of
this former fixes the number of constructors of the member, and the setup
lists a greater number than each ordinal in `children`. So the member has a
constructor at this ordinal, and its address opens to the bound root. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Read
open K.History.Reuse (UnderRoot)
open Core.Families.Nested (PublicBlock SourceGroup)
open private flat from Proof.EndToEnd.Readback.Pins.Trace

variable {key : OracleCircuit} {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  {ids : K.History.Assignment}

set_option maxRecDepth 10000 in
/-- The setup lists more constructors than each ordinal in `children`. -/
private theorem counts_checked : children.all (fun e =>
    (constructorCount generated e.1).any (fun n => decide (e.2.1 < n))) = true := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

/-- A constant under a setup root belongs to a block that has each listed
constructor of that root, and the log opens the address of this constructor. -/
theorem children_of_placed (replay : K.ExportCore.SetupReplay arena params log)
    (setup : K.History.Setup params log) {n : Nat} {b : K.History.Batch key params log}
    {p : PublicBlock} (placed : K.History.Reuse.Placed b ids p)
    (x : Core.Families.Constant) (hx : x ∈ p.constants)
    (under : UnderRoot log (arena n).toList (ids.address x.index)) :
    ∀ j name, (n, j, name) ∈ children → ∃ d, Child arena log n j d := by
  intro j name listed
  obtain ⟨count, found, below⟩ := Option.any_eq_true _ _ |>.mp
    (List.all_eq_true.mp counts_checked _ listed)
  obtain ⟨m', inside, _⟩ := placed.shape.owner hx
  obtain ⟨m, first⟩ : ∃ m, p.original.members[0]? = some m :=
    ⟨_, List.getElem?_eq_getElem (List.length_pos_of_mem inside)⟩
  have mem := List.mem_of_getElem? first
  obtain ⟨_, _, rooted⟩ := placed.shape.block.rooted
  obtain ⟨i, _, zero, ⟨bound, _, opened⟩, index⟩ := rooted.members (j := 0)
    (m := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩)
    (by simp only [SourceGroup.ofBlock, List.getElem?_map, first, Option.map_some])
  obtain rfl : i = 0 := Fin.ext zero
  change m.former.index = _ at index
  have opened := (congrArg ids.address index).trans (ids.address_slot _) ▸ opened
  cases (placed.shape.first_under setup.good setup.functional hx under first).eq setup.good
    ⟨_, _, _, opened⟩
  have size := constructorCount_eq replay setup.good found opened (placed.shape.members.former m mem)
  have lt : j < m.ctors.length := size ▸ of_decide_eq_true below
  obtain ⟨_, _, parent, own⟩ := placed.shape.block.pairs m mem (List.getElem?_eq_getElem lt)
  have eq := (K.Expressions.blocks_of_absorb setup.good opened).symm.trans
    (K.Expressions.blocks_of_absorb setup.good parent)
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨_, own⟩

/-! Controls: the exact counts, `False` without a constructor, and a node
that is an interface root instead of a bound root. -/

set_option maxRecDepth 10000 in
example : [2767, 2844, 5709, 6990, 4513, 2766].map (constructorCount generated) =
    [some 2, some 1, some 1, some 1, some 0, none] := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

end VLean.EndToEnd.ReservedNames.Catalog

#print axioms VLean.EndToEnd.ReservedNames.Catalog.children_of_placed
