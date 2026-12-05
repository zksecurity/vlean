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
    {binders indices : List Expr} {ni : Nat}
    (raw : cty.stripPis (ps.length + fs.length) = some (binders,
      Expr.mkAppN (.const n us) (ConLeche.structPsAt fs.length ps.length ++ indices)))
    (formed : WellDenotedTy M φ σ₀ ρ₀ cty)
    (args : FitsS (teleS M φ (ps.length + fs.length) cty) (ps ++ fs))
    (T : TeleS V ps.length) (U : List V → TeleS V ni) (g : List V → List V → V)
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

end VLean.TermAdmission
