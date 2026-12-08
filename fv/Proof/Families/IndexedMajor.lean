import Proof.Families.MajorPrefix

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Formation of the major's domain forces both portions of its
application spine to fit. This does not require the major to have a value. -/
theorem gradedIndexedMajor {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    {D : LfpDatum V} (recorded : D ∈ m.lfpBlocks) {i : Nat} (member : i < D.k)
    {pre : Nat} (enough : D.nP ≤ pre) {type body : ConLeche.Expr} {ds : List ConLeche.Expr}
    (shape : type.stripPis (pre+D.nIdx i) = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (D.member i) (D.lps.map .param))
        (((List.range D.nP).map (fun j => .bvar (pre+D.nIdx i-1-j))) ++ ConLeche.structPsAt 0 (D.nIdx i))) body))
    (φ : ConLeche.Name → Nat) (σ ρ : Nat → V) (xs : List V)
    (wd : WellDenoted m.M φ σ ρ type) (fit : FitsS (evalTele m.M φ σ (pre+D.nIdx i) ρ type) xs) :
    let ps := xs.take D.nP
    let indices := xs.drop pre
    FitsS (D.params φ) ps ∧ FitsS (D.ids i φ ps) indices ∧
      ∀ x : V, FitsS (evalTele m.M φ σ (pre+D.nIdx i+1) ρ type) (xs ++ [x]) ↔
        x ∈ˢ appList (m.M (D.member i) (D.lps.map φ)) (ps ++ indices) := by
  intro ps indices
  let rp := pre + D.nIdx i
  let bs : List ConLeche.Expr := (List.range D.nP).map (fun j => .bvar (rp-1-j))
  let ix := ConLeche.structPsAt 0 (D.nIdx i)
  let head := ConLeche.Expr.const (D.member i) (D.lps.map .param)
  let A := ConLeche.Expr.mkAppN head (bs ++ ix)
  have residual : piBody rp type = .forallE A body := (stripPis_snd_eq_piBody _ shape).symm
  have strip : (type.stripPis rp).isSome = true := by change (type.stripPis (pre+D.nIdx i)).isSome = true; rw [shape]; rfl
  have len : xs.length = rp := fit.length_eq
  have nP : D.nP ≤ rp := Nat.le_trans enough (Nat.le_add_right ..)
  have values : bs.map (eval m.M φ σ (pushList xs ρ)) = ps := by
    apply map_eval_bvars (fun k => rp-1-k) _ _ (by simp [ps,List.length_take,len,nP])
    intro k hk
    simpa only [ps,List.getElem_take] using pushList_rev xs ρ len k (by omega)
  have indexValues : ix.map (eval m.M φ σ (pushList xs ρ)) = indices := by
    have length : indices.length = D.nIdx i := by simp [indices,len,rp]
    unfold ix ConLeche.structPsAt
    apply map_eval_bvars (fun j => 0+D.nIdx i-1-j) _ _ length
    intro j hj
    have h := pushList_rev xs ρ len (pre+j) (by dsimp [rp]; omega)
    rw [show rp-1-(pre+j) = 0+D.nIdx i-1-j by dsimp [rp]; omega] at h
    simpa only [indices,List.getElem_drop,Nat.add_comm] using h
  have he : eval m.M φ σ (pushList xs ρ) head = m.M (D.member i) (D.lps.map φ) := by
    simp [head,eval_const,List.map_map,Function.comp_def,ConLeche.Level.eval]
  let F := m.M (D.member i) (D.lps.map φ)
  have dom : eval m.M φ σ (pushList xs ρ) A = appList F (ps ++ indices) := by
    rw [show A = _ from rfl,eval_mkAppN_appList,he,List.map_append,values,indexValues]
  have typed := WD_piBody_of_fit rp strip wd fit
  rw [residual,WD_forallE] at typed
  have spine := ((WD_mkAppN_iff (bs ++ ix) head).mp typed.1).2.2
  rw [he,List.map_append,values,indexValues] at spine
  have proper := typed.2.1
  rw [dom] at proper
  obtain ⟨stepP,stepI⟩ := (SpineOk_append F ps indices).mp spine
  have tailNonPt : appList (appList F ps) indices ≠ pt := by rw [← appList_append]; exact proper.ne_pt
  have headNonPt : appList F ps ≠ pt := by
    intro h; exact tailNonPt (by rw [h,appList_pt])
  have tower := m.member_mem_tower recorded member φ
  have fp := fitsS_of_spineOk tower stepP headNonPt (by simp [ps,List.length_take,len,nP])
  have fi := fitsS_of_spineOk (appList_mem _ tower fp) stepI tailNonPt (by simp [indices,len,rp])
  refine ⟨((m.lfp_ok D recorded).1.parsFit i member φ _).mp fp,fi,?_⟩
  intro x
  constructor
  · intro full
    have one := (fitsS_evalTele_split rp 1 ρ (xs ++ [x]) strip full).2
    rw [List.take_left' len,List.drop_left' len,residual] at one
    exact dom ▸ one.1
  · intro hx
    apply fitsS_evalTele_join rp 1 ρ xs [x] strip len fit
    rw [residual]
    exact ⟨dom.symm ▸ hx,trivial⟩

end VLean.TermAdmission
