import Proof.Families.CandidateCrest
import Proof.Families.RecursiveBoundFrames
import ConLeche.Model.Inductives.CtorCrest

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Canonical family replacement preserves the selected candidate's
reading at every constructor prefix, including under function binders. -/
theorem candidateReplaceValue {V : Type _} [ConLeche.SetTheory V] (d : BlockData V)
    (names : d.names.length = d.k) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (params prior : List V) (X : Nat → V)
    (count : params.length = d.nP)
    (read : ∀ i, i < d.k → appList (M (d.names.getD i .anonymous) (d.lps.map φ)) params =
      d.toLfp.holeVal φ params X i) (e : ConLeche.Expr) (ρ : Nat → V) :
    let σ := blockFrame d.nP d.k params (d.toLfp.holes φ params X) prior
    eval M φ σ ρ (e.replaceApps (ConLeche.nestCanonSub d.names (d.lps.map .param) d.nP) 0 d.nP) =
      eval M φ σ ρ e := by
  intro σ
  have parameters : (List.range d.nP).map (fun i => σ (0+i)) = params := by
    apply List.ext_getElem
    · simpa using count.symm
    · intro i hi hp
      have before : i < d.nP := by simpa using hi
      simp only [List.getElem_map,List.getElem_range,Nat.zero_add,σ,blockFrame,before,ite_true]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp,Option.getD_some]
  apply eval_replaceApps
  intro c us out hit rank
  obtain ⟨i,valid,atName,rfl,rfl⟩ := ConLeche.nestCanonSub_some hit
  have member : i < d.k := names ▸ valid
  have entry : d.names.getD i .anonymous = c := by rw [List.getD_eq_getElem?_getD,atName]; rfl
  simp only [eval_fvar]
  rw [parameters,BlockData.lv_params]
  change blockFrame d.nP d.k params (d.toLfp.holes φ params X) prior (d.nP+i) = _
  rw [blockFrame_hole (by omega) (by omega),show d.nP+i-d.nP = i by omega,
    LfpDatum.holes_getD member,← read i member,entry]

end VLean.Core.Families
