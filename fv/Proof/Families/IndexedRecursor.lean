import Proof.Families.Recursor
import Proof.Families.ConstructorIndices

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The additional part of the stored recursor's spine is its index list.
-- The motive takes those indices before it takes the major.
noncomputable def indexedRecursorFamily {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) :
    GenFam V m.M 1 (fun _ => D.nP + 1 + D.nctors 0 + D.nIdx 0) where
  C := TgtCls.single D ψ (fun xs => xs.take D.nP) (fun _ => 0) (fun _ _ => True)
  ok := ⟨fun _ _ => (m.lfp_ok D recorded).1,fun _ _ => member⟩
  ℓ := ℓ
  rP := D.nP + 1 + D.nctors 0
  hrP := fun _ _ => Nat.le_add_right ..
  T := fun _ => evalTele m.M ψ ConLeche.σ₀ _ ConLeche.ρ₀ type
  mot := fun xs _ is x => appList (xs.getD D.nP empty) (is ++ [x])
  mn := fun xs _ j => xs.getD (D.nP+1+j) empty
  ihd := fun _ _ _ _ => []

theorem indexedRecursorSplit {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (row : ∀ (xs : List V) (major : V),
      FitsS (evalTele m.M ψ ConLeche.σ₀ (D.nP+1+D.nctors 0+D.nIdx 0+1) ConLeche.ρ₀ type) (xs ++ [major]) →
      let rP := D.nP+1+D.nctors 0
      let pre := xs.take rP
      let ps := pre.take D.nP
      let is := xs.drop rP
      let fam := appList (m.M (D.member 0) (D.lps.map ψ))
      FitsS (D.params ψ) ps ∧ FitsS (D.ids 0 ψ ps) is ∧ major ∈ˢ fam (ps ++ is) ∧
      (∀ ys, FitsS (D.ids 0 ψ ps) ys → ∀ a, a ∈ˢ fam (ps ++ ys) →
        appList (pre.getD D.nP empty) (ys ++ [a]) ∈ˢ (univ ℓ : V)) ∧
      (∀ j i fs, i ∈ˢ D.idx ψ ps 0 → D.HFits ψ ps (D.carrier ψ ps) i 0 j fs →
        appList (pre.getD (D.nP+1+j) empty) fs ∈ˢ appList (pre.getD D.nP empty)
          (projList (D.nIdx 0) i ++ [appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (ps ++ fs)])) ∧
      (ℓ ≠ 0 → D.w ψ = 0 → ∀ j k i fs gs, i ∈ˢ D.idx ψ ps 0 →
        D.HFits ψ ps (D.carrier ψ ps) i 0 j fs → D.HFits ψ ps (D.carrier ψ ps) i 0 k gs → j = k ∧ fs = gs)) :
    (indexedRecursorFamily m D recorded member ψ type ℓ).Split := by
  let G := indexedRecursorFamily m D recorded member ψ type ℓ
  intro c hc xs x fit
  obtain rfl : c = 0 := by omega
  let pre := xs.take G.rP
  obtain ⟨params,indices,major,motive,minor,license⟩ := row xs x fit
  have live : G.C.Live pre 0 := ⟨trivial,params⟩
  refine ⟨GenFam.good_of ?_ ?_ ?_ ?_ (plainClassInd G pre (fun _ _ _ => rfl)),live,indices,major⟩
  · intro c hc hl is hi a ha
    obtain rfl : c = 0 := by omega
    rw [← TgtCls.former_eq G.ok hc hl hi] at ha
    exact motive is hi a ha
  · intro c hc j hj i fs hi hf q hq
    contradiction
  · intro c hc j hj i fs hi hf hs len _
    obtain rfl : c = 0 := by omega
    obtain rfl : hs = [] := List.length_eq_zero_iff.mp len
    rw [List.append_nil]
    have atIndex := TgtCls.idx_of_mem_Is hi
    have value := (m.lfp_ok D recorded).1.ctor 0 (G.ok.lt_N hc) j ψ (pre.take D.nP) fs i params atIndex hf
    have branch := minor j i fs atIndex hf
    change appList (pre.getD (D.nP+1+j) empty) fs ∈ˢ appList (pre.getD D.nP empty)
      (projList (D.nIdx 0) i ++ [appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) (pre.take D.nP ++ fs)]) at branch
    rw [value] at branch
    exact branch
  · intro wide c hc prop i hi j fs k gs hfs hgs
    obtain rfl : c = 0 := by omega
    exact license wide prop j k i fs gs (TgtCls.idx_of_mem_Is hi) hfs hgs

theorem indexedRecursorBody {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) {ds : List ConLeche.Expr}
    (result : type.stripPis (D.nP+1+D.nctors 0+D.nIdx 0+1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (D.nP+1+D.nctors 0+D.nIdx 0-D.nP)) (ConLeche.structPsAt 1 (D.nIdx 0))) (.bvar 0)))
    (as : List V) (fit : FitsS (teleS m.M ψ (D.nP+1+D.nctors 0+D.nIdx 0+1) type) as) :
    (indexedRecursorFamily m D recorded member ψ type ℓ).B 0 as =
      bodyS m.M ψ (D.nP+1+D.nctors 0+D.nIdx 0+1) type as := by
  let pre := D.nP+1+D.nctors 0
  let idx := D.nIdx 0
  have len : as.length = pre+idx+1 := fit.length_eq
  have cut : as.dropLast.length = pre+idx := by simp [len]
  have hn : D.nP < pre := by dsimp [pre]; omega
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
  have motive : pushList as ConLeche.ρ₀ (pre+idx-D.nP) = (as.dropLast.take pre).getD D.nP empty := by
    have h := pushList_rev as ConLeche.ρ₀ len D.nP (by omega)
    rw [show pre+idx+1-1-D.nP = pre+idx-D.nP by omega] at h
    rw [h,List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left hn]
    have atMot : as[D.nP]? = some as[D.nP] := by simp [show D.nP < as.length by omega]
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
  change appList ((as.dropLast.take pre).getD D.nP empty) (tail ++ [as.getLastD pt]) =
    app (appList (pushList as ConLeche.ρ₀ (pre+idx-D.nP)) _) (pushList as ConLeche.ρ₀ 0)
  rw [motive,indexValues,major,appList_append]; rfl

theorem indexedRecursorTyped {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (split : (indexedRecursorFamily m D recorded member ψ type ℓ).Split)
    {ds : List ConLeche.Expr}
    (result : type.stripPis (D.nP+1+D.nctors 0+D.nIdx 0+1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (D.nP+1+D.nctors 0+D.nIdx 0-D.nP)) (ConLeche.structPsAt 1 (D.nIdx 0))) (.bvar 0))) :
    ((indexedRecursorFamily m D recorded member ψ type ℓ).fam split).leaf 0 ∈ˢ evalS m.M ψ type := by
  apply recLeaf_const_ty ((indexedRecursorFamily m D recorded member ψ type ℓ).fam split) (c := 0) (by decide)
  · rw [result]; rfl
  · exact TeleEq.refl _
  · exact indexedRecursorBody m D recorded member ψ type ℓ result

end VLean.TermAdmission
