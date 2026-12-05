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

private theorem candidateParametersAt (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs : List V) :
    (ConLeche.structPsAt fs.length ps.length).map (eval M φ ConLeche.σ₀ (pushList (ps ++ fs) ConLeche.ρ₀)) = ps := by
  apply List.ext_getElem
  · simp [ConLeche.structPsAt]
  · intro j hl hr
    simp only [ConLeche.structPsAt,List.getElem_map,List.getElem_range,eval_bvar,pushList_append]
    rw [pushList_ge _ _ _ (by omega),pushList_lt _ _ _ (by omega)]
    have hrev : fs.length + ps.length - 1 - j - fs.length < ps.reverse.length := by
      rw [List.length_reverse]
      omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hrev,Option.getD_some,List.getElem_reverse]
    congr 1
    omega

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

/-- The stored result spine is read at the same candidate used to check
its fields. Formation rules out an index application outside its domain. -/
theorem candidateConstructorIndexFit (d : BlockData V) (c : Nat) (φ : ConLeche.Name → Nat)
    (ps fs : List V) (X : Nat → V)
    (sized : InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X) (member : c < d.toLfp.N)
    (M : ConLeche.Name → List Nat → V) (cty : ConLeche.Expr) {n : ConLeche.Name}
    {us : List ConLeche.Level} {binders indices : List ConLeche.Expr}
    (raw : cty.stripPis (ps.length + fs.length) = some (binders,
      ConLeche.Expr.mkAppN (.const n us) (ConLeche.structPsAt fs.length ps.length ++ indices)))
    (formed : WellDenotedTy M φ ConLeche.σ₀ ConLeche.ρ₀ cty)
    (args : FitsS (teleS M φ (ps.length + fs.length) cty) (ps ++ fs))
    (read : appList (M n (us.map (·.eval φ))) ps = d.toLfp.holeVal φ ps X c)
    (count : indices.length = d.nIdx c) :
    FitsS (d.ids c φ ps) (indices.map (eval M φ ConLeche.σ₀ (pushList (ps ++ fs) ConLeche.ρ₀))) := by
  have atTail := WDTy_piBody_of_fitC _ (by rw [raw]; rfl) formed args
  rw [← stripPis_snd_eq_piBody _ raw] at atTail
  exact candidateEndpointFits d c φ ps X sized member M ConLeche.σ₀
    (pushList (ps ++ fs) ConLeche.ρ₀) (.const n us) (ConLeche.structPsAt fs.length ps.length) indices
    (candidateParametersAt M φ ps fs) read count atTail

end VLean.Core.Families
