import ConLeche.Model.Inductives.BlockCtors

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name Expr ρ₀ σ₀)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

private theorem parametersAt (M : Name → List Nat → V) (φ : Name → Nat) (ps fs : List V) :
    (ConLeche.structPsAt fs.length ps.length).map (eval M φ σ₀ (pushList (ps ++ fs) ρ₀)) = ps := by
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

-- Formation of the stored constructor supplies a graded result at every
-- fitting spine. An out-of-domain application of a former would instead
-- evaluate to the point, which cannot denote a type.
theorem constructorIndexFit (M : Name → List Nat → V) (φ : Name → Nat)
    (ps fs : List V) (cty : Expr) {n : Name} {us : List ConLeche.Level}
    {binders indices : List Expr} {np ni : Nat}
    (raw : cty.stripPis (ps.length + fs.length) = some (binders,
      Expr.mkAppN (.const n us) (ConLeche.structPsAt fs.length ps.length ++ indices)))
    (formed : WellDenotedTy M φ σ₀ ρ₀ cty)
    (args : FitsS (teleS M φ (ps.length + fs.length) cty) (ps ++ fs))
    (T : TeleS V np) (U : List V → TeleS V ni) (g : List V → List V → V)
    (former : M n (us.map (·.eval φ)) = lamTele T fun vs => lamTele (U vs) (g vs))
    (params : FitsS T ps) (len : indices.length = ni) :
    FitsS (U ps) (indices.map (eval M φ σ₀ (pushList (ps ++ fs) ρ₀))) := by
  have shaped : (cty.stripPis (ps.length + fs.length)).isSome = true := by rw [raw]; rfl
  have atTail := WDTy_piBody_of_fitC _ shaped formed args
  rw [← stripPis_snd_eq_piBody _ raw] at atTail
  obtain ⟨wd,grade⟩ := atTail
  have sp := ((WD_mkAppN_iff _ _).mp wd).2.2
  rw [List.map_append,parametersAt,eval_const,former] at sp
  rw [eval_mkAppN_appList,List.map_append,parametersAt,eval_const,former,appList_append,
    appList_lamTele _ params] at grade
  have after : ∀ (vs : List V) (f : V) (xs : List V), SpineOk f (vs ++ xs) → SpineOk (appList f vs) xs := by
    intro vs
    induction vs with
    | nil => exact fun _ _ h => h
    | cons a vs ih =>
      intro f xs h
      exact ih _ _ h.2
  have tail := after ps _ _ sp
  rw [appList_lamTele _ params] at tail
  exact fitsS_of_appList_lamTele _ _ _ (by rw [List.length_map,len]) tail grade.ne_pt

-- The staged former's leaf really returns its least-fixed-point fibre.
-- At the constructor's endpoint this pins the index telescope used by
-- the preceding fit lemma, including in Prop.
theorem constructorIndexFitAt {M M' : Name → List Nat → V} {p : ConLeche.BlockShape}
    (isorts : List (List ConLeche.Level)) {c j : Nat}
    (localLv : (BlockData.ofRun M p isorts).LvLocal) (φ : Name → Nat) (ps fs : List V)
    {binders indices : List Expr}
    (raw : (blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2) = some (binders,
      Expr.mkAppN (.const (p.memberNames.getD c .anonymous) (p.lps.map .param))
        (ConLeche.structPsAt (blkCtor p c j).2 p.nP ++ indices)))
    (formed : WellDenotedTy M' φ σ₀ ρ₀ (blkCtor p c j).1.type)
    (args : FitsS (teleS M' φ (p.nP + (blkCtor p c j).2) (blkCtor p c j).1.type) (ps ++ fs))
    (former : M' (p.memberNames.getD c .anonymous) = (BlockData.ofRun M p isorts).formerLeaf c)
    (paramFit : FitsS ((BlockData.ofRun M p isorts).params φ) ps)
    (len : indices.length = (blkMem p c).nIdx) :
    FitsS ((BlockData.ofRun M p isorts).ids c φ ps)
      (indices.map (eval M' φ σ₀ (pushList (ps ++ fs) ρ₀))) := by
  let d := BlockData.ofRun M p isorts
  have paramLen : ps.length = p.nP := paramFit.length_eq
  have fieldLen : fs.length = (blkCtor p c j).2 := by
    have := args.length_eq
    rw [List.length_append,paramLen] at this
    exact Nat.add_left_cancel this
  have formerAt : M' (p.memberNames.getD c .anonymous) ((p.lps.map ConLeche.Level.param).map (·.eval φ)) =
      lamTele (d.params φ) fun vs => lamTele (d.ids c φ vs) fun is =>
        app (d.toLfp.carrier φ vs c) (ptAt (d.u c φ) (mkTower is)) := by
    rw [List.map_map,show ((fun u : ConLeche.Level => u.eval φ) ∘ ConLeche.Level.param) = φ from rfl,former]
    let ψ := ConLeche.Level.assign p.lps (p.lps.map φ)
    change (lamTele (d.params ψ) fun vs => lamTele (d.ids c ψ vs) fun is =>
        app (d.toLfp.carrier ψ vs c) (ptAt (d.u c ψ) (mkTower is))) = _
    have loc : d.LvLocal := localLv
    obtain ⟨grade,pars,_,idx,idxGrade,fields,res⟩ := loc ψ φ (fun i hi => BlockData.assign_map_local φ p.lps i hi)
    have car := d.carrier_congr grade idx idxGrade fields res
    simp only [pars,idx,idxGrade,car]
  have fit : FitsS (teleS M' φ (ps.length + fs.length) (blkCtor p c j).1.type) (ps ++ fs) := by
    rw [show ps.length + fs.length = p.nP + (blkCtor p c j).2 by omega]
    exact args
  exact constructorIndexFit M' φ ps fs _ (by simpa only [paramLen,fieldLen] using raw) formed fit
    (d.params φ) (d.ids c φ) _ formerAt paramFit len

end VLean.TermAdmission
