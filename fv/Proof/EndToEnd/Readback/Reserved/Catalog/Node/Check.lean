import Proof.EndToEnd.Readback.Reserved.Catalog
import Proof.EndToEnd.Readback.Reserved.Catalog.Read.Check
import Proof.K.History.Stage.DirectTypes.Root

/-! A computable classification of one setup node. A point has an address
header other than that of a family member. A member of a family opens to its
header and to the bound root of a listed family. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog.Node
open Swirl K J0 Read
open K.Expressions (blocks)
open K.History.Reuse (UnderRoot)

/-- A listed point whose header does not announce a family member. -/
def pointOk (next : Next) (n : Nat) : Bool :=
  pointNodes.contains n &&
    match inputs next n with
    | some (header :: _) =>
      match word header with
      | some (t :: _) => decide (t ≠ 54)
      | _ => false
    | _ => false

/-- An address of a family member under a listed bound root. -/
def memberOk (next : Next) (n : Nat) : Bool :=
  match inputs next n with
  | some [header, bound] =>
    (reservedRoots ++ roots).contains bound &&
      match word header with
      | some [t, a, b, c, e, _, _, _] =>
        decide (t = 54) && decide ([a, b, c, e] = [7760997, 6385249, 6579314, 17048576])
      | _ => false
  | _ => false

def nodeOk (next : Next) (n : Nat) : Bool := pointOk next n || memberOk next n

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

theorem pointOk_reads (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    {n : Nat} (ok : pointOk generated n = true) :
    n ∈ pointNodes ∧ ((blocks log (arena n).toList).headD []).head? ≠ some 54 := by
  rw [pointOk, Bool.and_eq_true, List.contains_iff_mem] at ok
  obtain ⟨listed, ok⟩ := ok
  refine ⟨listed, ?_⟩
  split at ok
  · rename_i header tail found
    split at ok
    · rename_i t fields at_
      rw [inputs_blocks replay good found, List.map_cons, word_eq replay at_]
      exact fun eq => of_decide_eq_true ok (Option.some.inj eq)
    · cases ok
  · cases ok

theorem memberOk_under (replay : ExportCore.SetupReplay arena params log) {n : Nat}
    (ok : memberOk generated n = true) :
    ∃ r ∈ reservedRoots ++ roots, UnderRoot log (arena r).toList (arena n).toList := by
  unfold memberOk at ok
  split at ok
  · rename_i header bound found
    rw [Bool.and_eq_true, List.contains_iff_mem] at ok
    obtain ⟨listed, ok⟩ := ok
    split at ok
    · rename_i t a b c e role i j at_
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true] at ok
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ok
      have opened := inputs_absorbed replay found
      rw [List.map_cons, List.map_singleton, word_eq replay at_] at opened
      exact ⟨bound, listed, role, i, j, opened⟩
    · cases ok
  · cases ok

end VLean.EndToEnd.ReservedNames.Catalog.Node
