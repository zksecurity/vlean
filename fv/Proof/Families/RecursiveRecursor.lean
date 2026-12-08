import Proof.Families.Recursor
import Proof.Families.ConstructorIndices
import ConLeche.Model.Inductives.GenClsData

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The additional part of the stored recursor's spine is its index list.
-- The motive takes those indices before it takes the major.
noncomputable def recursiveRecursorFamily {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V)) :
    GenFam V m.M 1 (fun _ => D.nP + 1 + D.nctors 0 + D.nIdx 0) where
  C := TgtCls.single D ψ (fun xs => xs.take D.nP) (fun _ => 0) (fun _ _ => True)
  ok := ⟨fun _ _ => (m.lfp_ok D recorded).1,fun _ _ => member⟩
  ℓ := ℓ
  rP := D.nP + 1 + D.nctors 0
  hrP := fun _ _ => Nat.le_add_right ..
  T := fun _ => evalTele m.M ψ ConLeche.σ₀ _ ConLeche.ρ₀ type
  mot := fun xs _ is x => appList (xs.getD D.nP empty) (is ++ [x])
  mn := fun xs _ j => xs.getD (D.nP+1+j) empty
  ihd := calls

/-- The recursive calls are justified by induction on the recorded least
fixed point, through their actual function-field telescopes. -/
theorem recursiveClassInd {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V)) (front : List V)
    (crest : GenCallCrest (recursiveRecursorFamily m D recorded member ψ type ℓ calls).C 1 D ψ
      (fun xs => xs.take D.nP) calls front) :
    let G := recursiveRecursorFamily m D recorded member ψ type ℓ calls
    G.C.ClassInd 1 (G.call front) front := by
  intro G
  exact classInd_genCall G.ok (fun _ _ => ⟨rfl,rfl,rfl⟩) crest

/-- Calls extracted from the walked constructor fields land in the
recorded carrier. This is the call premise of the semantic recursion
step, alongside the class-induction premise above. -/
theorem recursiveCallLanding {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V)) (front : List V)
    (crest : GenCallCrest (recursiveRecursorFamily m D recorded member ψ type ℓ calls).C 1 D ψ
      (fun xs => xs.take D.nP) calls front) :
    let G := recursiveRecursorFamily m D recorded member ψ type ℓ calls
    ∀ c, c < 1 → ∀ j, j < G.C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ G.C.Is front c → G.C.fit front c i j fs → ∀ q ∈ calls front c j fs, q.t < 1 ∧
        ∀ bs, FitsS q.tele bs →
          tagged q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) ∈ˢ unionSet 1 (G.C.Is front) (G.C.Cr front) := by
  intro G c hc j hj i fs index fit q atCall
  have live := TgtCls.live_of_mem_Is index
  have atIndex : i ∈ˢ D.idx ψ (front.take D.nP) 0 := TgtCls.idx_of_mem_Is index
  have sized := lfpTuple_mem (D.w ψ) D.N (D.idx ψ (front.take D.nP)) (D.Φ ψ (front.take D.nP))
  obtain ⟨target,callee,_,field,values,memberAt⟩ := crest (D.carrier ψ (front.take D.nP)) sized
    (fun _ _ _ _ _ h => h) c hc live i atIndex j fs fit q atCall
  refine ⟨target,?_⟩
  intro bs fits
  obtain ⟨indices,applied⟩ := values bs fits
  apply tagged_mem_unionSet target (G.C.tupOf_mem_Is callee indices)
  have value := appList_mem _ memberAt fits
  have hole : (D.holes ψ (front.take D.nP) (D.carrier ψ (front.take D.nP))).getD 0 empty =
      D.holeVal ψ (front.take D.nP) (D.carrier ψ (front.take D.nP)) 0 := by
    rw [LfpDatum.holes,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range member,
      Option.map_some,Option.getD_some]
  change appList (fs.getD field empty) bs ∈ˢ appList
    ((D.holes ψ (front.take D.nP) (D.carrier ψ (front.take D.nP))).getD 0 empty) (q.is bs) at value
  change FitsS (D.ids 0 ψ (front.take D.nP)) (q.is bs) at indices
  rw [hole,LfpDatum.holeVal_app indices,← applied] at value
  exact value

theorem recursiveRecursorBody {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) (calls : List V → Nat → Nat → List V → List (GenIh V)) {ds : List ConLeche.Expr}
    (result : type.stripPis (D.nP+1+D.nctors 0+D.nIdx 0+1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (D.nP+1+D.nctors 0+D.nIdx 0-D.nP)) (ConLeche.structPsAt 1 (D.nIdx 0))) (.bvar 0)))
    (as : List V) (fit : FitsS (teleS m.M ψ (D.nP+1+D.nctors 0+D.nIdx 0+1) type) as) :
    (recursiveRecursorFamily m D recorded member ψ type ℓ calls).B 0 as =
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

theorem recursiveRecursorTyped {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) (calls : List V → Nat → Nat → List V → List (GenIh V))
    (split : (recursiveRecursorFamily m D recorded member ψ type ℓ calls).Split)
    {ds : List ConLeche.Expr}
    (result : type.stripPis (D.nP+1+D.nctors 0+D.nIdx 0+1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (D.nP+1+D.nctors 0+D.nIdx 0-D.nP)) (ConLeche.structPsAt 1 (D.nIdx 0))) (.bvar 0))) :
    ((recursiveRecursorFamily m D recorded member ψ type ℓ calls).fam split).leaf 0 ∈ˢ evalS m.M ψ type := by
  apply recLeaf_const_ty ((recursiveRecursorFamily m D recorded member ψ type ℓ calls).fam split) (c := 0) (by decide)
  · rw [result]; rfl
  · exact TeleEq.refl _
  · exact recursiveRecursorBody m D recorded member ψ type ℓ calls result

end VLean.TermAdmission
