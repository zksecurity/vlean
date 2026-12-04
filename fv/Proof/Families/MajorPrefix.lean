import ConLeche.Model.Inductives.StructBody
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.GenFitRun
import ConLeche.Model.RuleEqsSound

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- The raw recursor's last domain applies the recorded former to the
-- first arguments of the prefix. Its grading forces even an empty
-- family's parameters to fit, before a major is provided.
theorem gradedMajorPrefix {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    {D : LfpDatum V} (recorded : D ∈ m.lfpBlocks) {i : Nat} (member : i < D.k)
    {rp : Nat} (enough : D.nP ≤ rp) {type body : ConLeche.Expr} {ds : List ConLeche.Expr}
    (shape : type.stripPis rp = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (D.member i) (D.lps.map .param))
        ((List.range D.nP).map (fun i => .bvar (rp-1-i)))) body))
    (φ : ConLeche.Name → Nat) (σ ρ : Nat → V) (xs : List V)
    (wd : WellDenoted m.M φ σ ρ type) (fit : FitsS (evalTele m.M φ σ rp ρ type) xs) :
    FitsS (D.params φ) (xs.take D.nP) ∧
      ∀ x : V, FitsS (evalTele m.M φ σ (rp+1) ρ type) (xs ++ [x]) ↔
        x ∈ˢ appList (m.M (D.member i) (D.lps.map φ)) (xs.take D.nP) := by
  let bs : List ConLeche.Expr := (List.range D.nP).map (fun i => .bvar (rp-1-i))
  let head := ConLeche.Expr.const (D.member i) (D.lps.map .param)
  let A := ConLeche.Expr.mkAppN head bs
  have residual : piBody rp type = .forallE A body := (stripPis_snd_eq_piBody _ shape).symm
  have strip : (type.stripPis rp).isSome = true := by rw [shape]; rfl
  have len := fit.length_eq
  have values : bs.map (eval m.M φ σ (pushList xs ρ)) = xs.take D.nP := by
    apply map_eval_bvars (fun k => rp-1-k) _ _ (by simp [List.length_take,len,enough])
    intro k hk
    simpa only [List.getElem_take] using pushList_rev xs ρ len k (by omega)
  have he : eval m.M φ σ (pushList xs ρ) head = m.M (D.member i) (D.lps.map φ) := by
    simp [head,eval_const,List.map_map,Function.comp_def,ConLeche.Level.eval]
  have dom : eval m.M φ σ (pushList xs ρ) A = appList (m.M (D.member i) (D.lps.map φ)) (xs.take D.nP) := by
    rw [show A = _ from rfl,eval_mkAppN_appList,he,values]
  have typed := WD_piBody_of_fit rp strip wd fit
  rw [residual,WD_forallE] at typed
  have spine := ((WD_mkAppN_iff bs head).mp typed.1).2.2
  rw [he,values] at spine
  have proper := typed.2.1
  rw [dom] at proper
  refine ⟨((m.lfp_ok D recorded).1.parsFit i member φ _).mp
    (fitsS_of_spineOk (m.member_mem_tower recorded member φ) spine proper.ne_pt
      (by simp [List.length_take,len,enough])),?_⟩
  intro x
  constructor
  · intro full
    have := (fitsS_evalTele_split rp 1 ρ (xs ++ [x]) strip full).2
    rw [List.take_left' len,List.drop_left' len,residual] at this
    exact dom ▸ this.1
  · intro hx
    apply fitsS_evalTele_join rp 1 ρ xs [x] strip len fit
    rw [residual]
    exact ⟨dom.symm ▸ hx,trivial⟩

end VLean.AdmissionSoundness
