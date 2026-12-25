import Proof.EndToEnd.Readback.Reserved.Catalog.Node.Check
import Proof.EndToEnd.Readback.Reserved.Catalog.Scope

/-! Every catalog node with an unprotected name is a listed point or an
address under the bound root of a listed family. The nested Lean.Syntax
family is outside both lists. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Read
open K.Expressions (blocks)
open private flat from Proof.EndToEnd.Readback.Pins.Trace

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

private def nodes : List (Nat × ConLeche.Name) := dependencies ++ extra ++ recursors

private def excluded (name : ConLeche.Name) : Bool :=
  decide (name = Core.Admission.Reserved.leanSyntaxName) ||
    decide (name ∈ Core.Admission.Reserved.protectedNames)

set_option maxRecDepth 10000 in
/-- Slices of the catalog are separate reductions, which bounds the memory
of the kernel's caches. -/
private theorem slices_checked : ∀ k < 18,
    ((nodes.drop (16 * k)).take 16).all
      (fun e => excluded e.2 || Node.nodeOk generated e.1) = true := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  intro k hk
  interval_cases k <;> decide +kernel

private theorem node_checked {e : Nat × ConLeche.Name} (mem : e ∈ nodes) :
    (excluded e.2 || Node.nodeOk generated e.1) = true := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  have size : nodes.length = 277 := by decide +kernel
  refine List.all_eq_true.mp (slices_checked (i / 16) (by omega)) _
    (List.mem_of_getElem? (i := i % 16) ?_)
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)), List.getElem?_drop, Nat.div_add_mod,
    List.getElem?_eq_getElem lt]

/-- An unprotected catalog node other than Lean.Syntax is a listed point, or
opens to the bound root of a listed family. -/
theorem classify (replay : K.ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {n : Nat} {name : ConLeche.Name} (at_ : (n, name) ∈ dependencies ++ extra ++ recursors)
    (other : name ≠ Core.Admission.Reserved.leanSyntaxName)
    (free : name ∉ Core.Admission.Reserved.protectedNames) :
    (n ∈ pointNodes ∧ ((blocks log (arena n).toList).headD []).head? ≠ some 54) ∨
    ∃ r ∈ reservedRoots ++ roots,
      K.History.Reuse.UnderRoot log (arena r).toList (arena n).toList := by
  have ok := node_checked at_
  simp only [excluded, Node.nodeOk, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (named | named) | point | member
  · exact absurd named other
  · exact absurd named free
  · exact .inl (Node.pointOk_reads replay good point)
  · exact .inr (Node.memberOk_under replay member)

/-! Controls: a family member is no point, a point is no family member, and
the nested Lean.Syntax family and a protected pin are in neither class. -/

set_option maxRecDepth 10000 in
example : Node.pointOk generated 894 = false ∧ Node.memberOk generated 894 = true ∧
    Node.pointOk generated 996 = true ∧ Node.memberOk generated 996 = false ∧
    Node.nodeOk generated 9639 = false ∧ Node.nodeOk generated 2398 = false := by
  unfold generated
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

end VLean.EndToEnd.ReservedNames.Catalog

#print axioms VLean.EndToEnd.ReservedNames.Catalog.classify
