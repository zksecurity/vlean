import Proof.Families.IndexedRule
import Proof.Families.FiredConstructor
import ConLeche.SetModel.IdxTuple

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At non-proof majors the injection determines the constructor and fields.
At the proof point the argument and index comparisons transport the full
constructor fit to the recursor's own parameters and indices. -/
theorem firedIndexedConstructor {M : ConLeche.Name → List Nat → V} {D : LfpDatum V}
    (cl : LfpClause M D) (one : 0 < D.k) {ψ : ConLeche.Name → Nat}
    {j : Nat} (ord : j < D.nctors 0) {ps qs fs is : List V}
    (left : FitsS (D.params ψ) ps) (right : FitsS (D.params ψ) qs)
    (indices : FitsS (D.ids 0 ψ ps) is)
    (fields : FitsS (D.fields ψ 0 j qs (D.holes ψ qs (D.carrier ψ qs))) fs)
    (major : appList (M (D.ctorName 0 j) (D.lps.map ψ)) (qs ++ fs) ∈ˢ
      appList (M (D.member 0) (D.lps.map ψ)) (ps ++ is))
    (compare : appList (M (D.ctorName 0 j) (D.lps.map ψ)) (qs ++ fs) = pt →
      qs = ps ∧ D.resIdx ψ 0 j qs (D.holes ψ qs (D.carrier ψ qs)) fs = is) :
    let i := ptAt (D.u 0 ψ) (mkTower is)
    appList (M (D.ctorName 0 j) (D.lps.map ψ)) (qs ++ fs) = D.inj ψ 0 j fs ∧
      D.HFits ψ ps (D.carrier ψ ps) i 0 j fs := by
  intro i
  let stored := D.resIdx ψ 0 j qs (D.holes ψ qs (D.carrier ψ qs)) fs
  let t := ptAt (D.u 0 ψ) (mkTower stored)
  have hc := Nat.lt_of_lt_of_le one cl.kN
  have fit : FitsS (D.ids 0 ψ qs) stored := cl.resIdxFit ψ qs right 0 hc j ord fs fields
  have isTyped := cl.idxOk ψ qs right 0 hc
  have atCtor : D.HFits ψ qs (D.carrier ψ qs) t 0 j fs := by
    refine ⟨ord,fields,fit.length_eq,fun k lt => ?_⟩
    rw [show t = ptAt (D.u 0 ψ) (mkTower stored) from rfl,projS_ptAt_mkTower isTyped fit lt]
    have bound : k < stored.length := fit.length_eq.symm ▸ lt
    change stored.getD k empty = stored.getD k pt
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]
  have tag := cl.ctor 0 hc j ψ qs fs t right (ptAt_mkTower_mem fit) atCtor
  refine ⟨tag,?_⟩
  by_cases zero : D.w ψ = 0
  · obtain ⟨sameP,sameI⟩ := compare (tag.trans (cl.mkZero _ zero 0 j fs))
    have same : t = i := congrArg (fun vs : List V => ptAt (D.u 0 ψ) (mkTower vs)) sameI
    rw [same,sameP] at atCtor
    exact atCtor
  · rw [cl.leaf 0 one ψ ps is left indices,tag] at major
    obtain ⟨k,vs,h,g⟩ := cl.carrier_case left hc (ptAt_mkTower_mem indices) major
    obtain ⟨rfl,rfl⟩ := cl.mkInj ψ zero 0 hc j fs k vs ord h.1 fields.length_eq h.2.1.length_eq g
    exact h

theorem readPinnedIndices {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {type : ConLeche.Expr} {n np rP ni : Nat} {xs ys : List V} (len : xs.length = rP + ni)
    {k : ConLeche.Name} {us : List ConLeche.Level} {args : List ConLeche.Expr}
    (body : piBody n type = ConLeche.Expr.mkAppN (.const k us) args) (argLen : args.length = np + ni)
    (pin : IotaIndexPin M φ type n ys np (rP + ni) rP xs) :
    (args.drop np).map (eval M φ ConLeche.σ₀ (pushList ys ConLeche.ρ₀)) = xs.drop rP := by
  by_cases zero : ni = 0
  · simp [zero] at argLen len
    rw [← argLen,← len,List.drop_length,List.drop_length]; rfl
  obtain ⟨H,cs,shape,size,pins⟩ := pin
  have ncs : cs.length = args.length := by
    rcases size with h | h
    · omega
    · rw [argLen,h,Nat.add_sub_cancel_left]
  have app := congrArg ConLeche.Expr.getAppArgs (body.symm.trans shape)
  simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append] at app
  have hnil : H.getAppArgs = [] := by
    apply List.length_eq_zero_iff.mp
    have := congrArg List.length app
    rw [List.length_append,ncs] at this
    omega
  rw [hnil,List.nil_append] at app
  subst cs
  apply List.ext_getElem (by simp [argLen,len])
  intro i hi hx
  have ilt : i < ni := by simpa [len] using hx
  have h := pins i (by rwa [Nat.add_sub_cancel_left])
  have ai : np+i < args.length := by omega
  have xi : rP+i < xs.length := by omega
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ai,List.getElem?_eq_getElem xi,
    Option.getD_some,List.getElem_map,List.getElem_drop] using h

end VLean.Core.Families
