import Proof.EndToEnd.Readback.Reserved.Catalog.Points
import Proof.EndToEnd.Readback.Reserved.Catalog.Node
import Proof.EndToEnd.Readback.Reserved.Catalog.Nested

/-! Classify the slot of an assigned dependency from its name. For the
optional constructors this uses the converse part of the assignment. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 K.History K.History.Reuse Core.Admission Core.Families
open Core.Families.Nested (PublicBlock)
open K.Expressions (blocks blocks_of_absorb)
open private other_tag from Proof.EndToEnd.Readback.Reserved.Routing

variable {key : OracleCircuit} {params : Array F} {arena : Nat → Vector F 8} {log : J0.Log}
  {ids : Assignment} {b : K.History.Batch key params log} {p : PublicBlock}

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

private theorem syntax_outside : Reserved.leanSyntaxName ∉ scope := by decide +kernel

private theorem child_roots : children.all (fun e => roots.contains e.1) = true := by decide

theorem locate (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (extended : Extended arena log ids) {i : Nat} {n : ConLeche.Name}
    (label : ids.name i = n) (inside : n ∈ scope) (free : n ∉ Reserved.protectedNames) :
    (∃ j ∈ pointNodes, ids.address i = (arena j).toList ∧
      ((blocks log (ids.address i)).headD []).head? ≠ some 54) ∨
    ∃ r ∈ reservedRoots ++ roots, UnderRoot log (arena r).toList (ids.address i) := by
  have ne : n ≠ Reserved.leanSyntaxName := by rintro rfl; exact syntax_outside inside
  unfold scope at inside
  rcases List.mem_append.mp (List.mem_of_mem_erase inside) with nodes|optional
  · obtain ⟨⟨j,name⟩, mem, rfl⟩ := List.mem_map.mp nodes
    have eq := ids.labels (label.trans (extended.1.all mem).symm)
    rw [eq, ids.address_slot]
    rcases classify replay good mem ne free with ⟨hit,tag⟩|placed
    · exact .inl ⟨j,hit,rfl,tag⟩
    · exact .inr placed
  · obtain ⟨⟨r,j,name⟩, mem, rfl⟩ := List.mem_map.mp optional
    obtain ⟨d, opened, rfl⟩ := extended.2.2 i r j name mem label
    rw [ids.address_slot]
    have root : r ∈ roots := List.contains_iff_mem.mp (List.all_eq_true.mp child_roots _ mem)
    exact .inr ⟨r,List.mem_append_right _ root,1,0,ofNat j,opened⟩

theorem locate_member (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (extended : Extended arena log ids) (placed : Placed b ids p)
    {x : Constant} (mem : x ∈ p.constants) (label : ids.name x.index = x.name)
    (inside : x.name ∈ scope) (free : x.name ∉ Reserved.protectedNames) :
    ∃ r ∈ reservedRoots ++ roots, UnderRoot log (arena r).toList (ids.address x.index) := by
  rcases locate replay good extended label inside free with ⟨_,_,_,tag⟩|found
  · obtain ⟨m, hm, own⟩ := placed.shape.owner mem
    obtain ⟨bound, i, former⟩ := placed.shape.isFormer hm
    have under : UnderRoot log bound (ids.address x.index) := own.under good ⟨0,i,0,former⟩
    obtain ⟨_,_,_,h⟩ := under
    refine (tag ?_).elim
    rw [blocks_of_absorb good h]
    rfl
  · exact found

theorem locate_point (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (extended : Extended arena log ids) {q : Core.Admission.Point} {d : J0.Digest}
    (bound : K.Point.Binding log (Judgment.references log ids.slot) d q)
    (label : ids.name q.index = q.name) (inside : q.name ∈ scope)
    (free : q.name ∉ Reserved.protectedNames) :
    ∃ n ∈ pointNodes, d = (arena n).toList := by
  have addr : ids.address q.index = d :=
    (congrArg ids.address bound.index).trans (ids.address_slot d)
  have found := locate replay good extended label inside free
  rw [addr] at found
  rcases found with ⟨n, mem, eq, _⟩|⟨_,_,_,_,_,h⟩
  · exact ⟨n,mem,eq⟩
  · exact (other_tag (blocks_of_absorb good h) (.inl rfl) good bound).elim

end VLean.EndToEnd.ReservedNames.Catalog
