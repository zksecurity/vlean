import Proof.EndToEnd.Readback.Wrappers.Decode
import Proof.K.Point.Binding

/-! Read a bound point declaration at a node of the setup graph.

`Point.Binding` only says that some preimage of the address holds the fields of
the declaration. Without a collision that preimage is the one written by the
setup, so the header fixes the kind and the arity, and the decoder supplies the
type and the body. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb readDigest)
open Core.Admission (Point PointValue)
open K.Point (Binding)
open private path_logged from Proof.EndToEnd.Readback.Pins.Paths

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {table : Table}

/-- Compare every row of a table with the generated setup steps. -/
def checkTable (table : Table) : Bool :=
  table.all fun e => check (fun i => SetupData.steps.toList[i]?) e.1 e.2.reverse

theorem Traced.of_check (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (checked : checkTable table = true) : Traced arena log table := by
  intro n xs found
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
  have opening := path_logged replay
    (List.all_eq_true.mp checked (n, xs) (by rw [eq]; simp))
  rw [List.reverse_reverse] at opening
  exact blocks_of_absorb good opening

/-- The kind, the arity and the term digests of a point bound to a setup node. -/
theorem Traced.point (traced : Traced arena log table)
    (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {refs : Expressions.References} {p : Point} {n h l t kind arity : Nat} {tail : List Nat}
    (binding : Binding log refs (arena n).toList p)
    (found : table.lookup n = some (h :: l :: t :: tail)) (head : declarationAt h = some (kind, arity)) :
    (K.Point.tag p.value).val = kind ∧ p.universes = arity ∧
      p.type = readDigest log refs (arena t).toList ∧
      K.Point.bodies p.value = tail.map fun i => readDigest log refs (arena i).toList := by
  obtain ⟨ar, label, ty, rest, opened, universes, type, bodies⟩ := binding.fields
  have same := (blocks_of_absorb good opened).symm.trans (traced n _ found)
  simp only [List.map_cons, List.cons.injEq] at same
  obtain ⟨first, _, rfl, rfl⟩ := same
  obtain ⟨tag, scalar⟩ := declaration_limbs replay head
  rw [← first] at tag scalar
  exact ⟨tag, universes.trans scalar, type, by rw [bodies, List.map_map]; rfl⟩

private theorem definition_of_tag {v : PointValue} (h : (K.Point.tag v).val = 49) :
    ∃ e, v = .definition e := by
  cases v with
  | definition e => exact ⟨e, rfl⟩
  | _ => simp only [K.Point.tag] at h; exact absurd h (by decide)

/-- A point bound to the node of a definition whose type and body decode. -/
theorem Traced.definition (traced : Traced arena log table)
    (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {slot : J0.Digest → Nat} {p : Point} {n h l t b arity fuel : Nat} {type body : VLean.Expr}
    (binding : Binding log (Judgment.references log slot) (arena n).toList p)
    (found : table.lookup n = some [h, l, t, b]) (head : declarationAt h = some (49, arity))
    (typeAt : exprAt (fun i => slot (arena i).toList) table fuel t = some type)
    (bodyAt : exprAt (fun i => slot (arena i).toList) table fuel b = some body) :
    p.universes = arity ∧ p.type = type ∧ p.value = .definition body := by
  obtain ⟨tag, universes, ty, bodies⟩ := traced.point replay good binding found head
  obtain ⟨e, eq⟩ := definition_of_tag tag
  refine ⟨universes, ty.trans (exprAt_reads replay traced typeAt).eq, ?_⟩
  rw [eq] at bodies ⊢
  exact congrArg PointValue.definition
    ((List.cons.inj bodies).1.trans (exprAt_reads replay traced bodyAt).eq)

end VLean.EndToEnd.Pins
