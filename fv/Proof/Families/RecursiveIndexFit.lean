import Proof.Families.RecursiveTargetFit
import ConLeche.Semantics.EvalKit

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem SpineOk.afterPrefix (f : V) (ps xs : List V) (h : SpineOk f (ps ++ xs)) :
    SpineOk (appList f ps) xs := by
  induction ps generalizing f with
  | nil => exact h
  | cons p ps ih => exact ih _ h.2

/-- A recursive endpoint that denotes a type must use fitting indices.
The preceding parameter spine has already been tied to the candidate. -/
theorem candidateEndpointFits (d : BlockData V) (c : Nat) (φ : ConLeche.Name → Nat)
    (ps : List V) (X : Nat → V)
    (sized : InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X) (member : c < d.toLfp.N)
    (M : ConLeche.Name → List Nat → V) (σ ρ : Nat → V) (head : ConLeche.Expr)
    (params indices : List ConLeche.Expr)
    (paramValues : params.map (eval M φ σ ρ) = ps)
    (headValue : appList (eval M φ σ ρ head) ps = d.toLfp.holeVal φ ps X c)
    (count : indices.length = d.nIdx c)
    (typed : WellDenotedTy M φ σ ρ (head.mkAppN (params ++ indices))) :
    FitsS (d.ids c φ ps) (indices.map (eval M φ σ ρ)) := by
  have spine := ((WD_mkAppN_iff (params ++ indices) head).mp typed.1).2.2
  rw [List.map_append,paramValues] at spine
  have after := SpineOk.afterPrefix _ ps _ spine
  rw [headValue] at after
  have result := typed.2
  rw [eval_mkAppN_appList,List.map_append,paramValues,appList_append,headValue] at result
  exact candidateTargetFits d c φ ps X sized member _ (by rw [List.length_map,count]) after result

end VLean.Core.Families
