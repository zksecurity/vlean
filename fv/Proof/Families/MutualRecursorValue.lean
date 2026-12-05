import Proof.Families.MutualSplit

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The selected member reads its own motive from the shared prefix. -/
theorem mutualRecursorBody {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (ψ : Name → Nat)
    (types : Nat → ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V)) (c : Nat) (hc : c < D.k)
    {ds : List ConLeche.Expr}
    (result : (types c).stripPis (mutualRecursorPrefix D+D.nIdx c+1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (mutualRecursorPrefix D+D.nIdx c-(D.nP+c)))
        (ConLeche.structPsAt 1 (D.nIdx c))) (.bvar 0)))
    (as : List V) (fit : FitsS (teleS m.M ψ (mutualRecursorPrefix D+D.nIdx c+1) (types c)) as) :
    (mutualRecursorFamily m D recorded ψ types ℓ calls).B c as =
      bodyS m.M ψ (mutualRecursorPrefix D+D.nIdx c+1) (types c) as := by
  let pre := mutualRecursorPrefix D
  let idx := D.nIdx c
  have len : as.length = pre+idx+1 := fit.length_eq
  have cut : as.dropLast.length = pre+idx := by simp [len]
  have hn : D.nP+c < pre := by dsimp [pre,mutualRecursorPrefix]; omega
  have whole := fit.eq_dropLast
  let tail := as.dropLast.drop pre
  have lt : tail.length = idx := by simp [tail,cut]
  have major : pushList as ConLeche.ρ₀ 0 = as.getLastD pt := by
    have h := pushList_rev as ConLeche.ρ₀ len (pre+idx) (by omega)
    rw [show pre+idx+1-1-(pre+idx) = 0 by omega] at h
    rw [h]
    have atLast : as[pre+idx]? = some as[pre+idx] := by simp [show pre+idx < as.length by omega]
    conv at atLast => lhs; rw [whole,List.getElem?_append_right (by rw [cut]; exact Nat.le_refl _),cut,Nat.sub_self]
    exact Option.some.inj atLast.symm
  have motive : pushList as ConLeche.ρ₀ (pre+idx-(D.nP+c)) = (as.dropLast.take pre).getD (D.nP+c) empty := by
    have h := pushList_rev as ConLeche.ρ₀ len (D.nP+c) (by omega)
    rw [show pre+idx+1-1-(D.nP+c) = pre+idx-(D.nP+c) by omega] at h
    rw [h,List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left hn]
    have atMot : as[(D.nP+c)]? = some as[(D.nP+c)] := by simp [show (D.nP+c) < as.length by omega]
    conv at atMot => lhs; rw [whole,List.getElem?_append_left (by rw [cut]; omega)]
    rw [atMot]; rfl
  have indexValues : (ConLeche.structPsAt 1 idx).map (eval m.M ψ ConLeche.σ₀ (pushList as ConLeche.ρ₀)) = tail := by
    unfold ConLeche.structPsAt
    refine map_eval_bvars (fun i => 1+idx-1-i) _ tail lt ?_
    intro i hi
    have h := pushList_rev as ConLeche.ρ₀ len (pre+i) (by omega)
    rw [show pre+idx+1-1-(pre+i) = 1+idx-1-i by omega] at h
    rw [h]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by omega),← List.getElem?_eq_getElem (by omega)]
    rw [show tail[i]? = as.dropLast[pre+i]? by simp [tail,List.getElem?_drop,Nat.add_comm]]
    conv => lhs; rw [whole,List.getElem?_append_left (by rw [cut]; omega)]
  unfold bodyS
  rw [piBody_of_stripPis _ _ result,eval_app,eval_mkAppN_appList,eval_bvar,eval_bvar]
  change appList ((as.dropLast.take pre).getD (D.nP+c) empty) (tail ++ [as.getLastD pt]) =
    app (appList (pushList as ConLeche.ρ₀ (pre+idx-(D.nP+c))) _) (pushList as ConLeche.ρ₀ 0)
  rw [motive,indexValues,major,appList_append]; rfl


/-- The simultaneous recursive value inhabits each member's recursor type. -/
theorem mutualRecursorTyped {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (ψ : Name → Nat)
    (types : Nat → ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V))
    (split : (mutualRecursorFamily m D recorded ψ types ℓ calls).Split)
    (c : Nat) (hc : c < D.k) {ds : List ConLeche.Expr}
    (result : (types c).stripPis (mutualRecursorPrefix D+D.nIdx c+1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (mutualRecursorPrefix D+D.nIdx c-(D.nP+c)))
        (ConLeche.structPsAt 1 (D.nIdx c))) (.bvar 0))) :
    ((mutualRecursorFamily m D recorded ψ types ℓ calls).fam split).leaf c ∈ˢ evalS m.M ψ (types c) := by
  apply recLeaf_const_ty ((mutualRecursorFamily m D recorded ψ types ℓ calls).fam split) (c := c) hc
  · rw [result]; rfl
  · exact TeleEq.refl _
  · exact mutualRecursorBody m D recorded ψ types ℓ calls c hc result

end VLean.TermAdmission
