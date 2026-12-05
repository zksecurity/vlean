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
theorem firedMutualConstructor {M : ConLeche.Name → List Nat → V} {D : LfpDatum V}
    (cl : LfpClause M D) {c : Nat} (one : c < D.k) {ψ : ConLeche.Name → Nat}
    {j : Nat} (ord : j < D.nctors c) {ps qs fs is : List V}
    (left : FitsS (D.params ψ) ps) (right : FitsS (D.params ψ) qs)
    (indices : FitsS (D.ids c ψ ps) is)
    (fields : FitsS (D.fields ψ c j qs (D.holes ψ qs (D.carrier ψ qs))) fs)
    (major : appList (M (D.ctorName c j) (D.lps.map ψ)) (qs ++ fs) ∈ˢ
      appList (M (D.member c) (D.lps.map ψ)) (ps ++ is))
    (compare : appList (M (D.ctorName c j) (D.lps.map ψ)) (qs ++ fs) = pt →
      qs = ps ∧ D.resIdx ψ c j qs (D.holes ψ qs (D.carrier ψ qs)) fs = is) :
    let i := ptAt (D.u c ψ) (mkTower is)
    appList (M (D.ctorName c j) (D.lps.map ψ)) (qs ++ fs) = D.inj ψ c j fs ∧
      D.HFits ψ ps (D.carrier ψ ps) i c j fs := by
  intro i
  let stored := D.resIdx ψ c j qs (D.holes ψ qs (D.carrier ψ qs)) fs
  let t := ptAt (D.u c ψ) (mkTower stored)
  have hc := Nat.lt_of_lt_of_le one cl.kN
  have fit : FitsS (D.ids c ψ qs) stored := cl.resIdxFit ψ qs right c hc j ord fs fields
  have isTyped := cl.idxOk ψ qs right c hc
  have atCtor : D.HFits ψ qs (D.carrier ψ qs) t c j fs := by
    refine ⟨ord,fields,fit.length_eq,fun k lt => ?_⟩
    rw [show t = ptAt (D.u c ψ) (mkTower stored) from rfl,projS_ptAt_mkTower isTyped fit lt]
    have bound : k < stored.length := fit.length_eq.symm ▸ lt
    change stored.getD k empty = stored.getD k pt
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]
  have tag := cl.ctor c hc j ψ qs fs t right (ptAt_mkTower_mem fit) atCtor
  refine ⟨tag,?_⟩
  by_cases zero : D.w ψ = 0
  · obtain ⟨sameP,sameI⟩ := compare (tag.trans (cl.mkZero _ zero c j fs))
    have same : t = i := congrArg (fun vs : List V => ptAt (D.u c ψ) (mkTower vs)) sameI
    rw [same,sameP] at atCtor
    exact atCtor
  · rw [cl.leaf c one ψ ps is left indices,tag] at major
    obtain ⟨k,vs,h,g⟩ := cl.carrier_case left hc (ptAt_mkTower_mem indices) major
    obtain ⟨rfl,rfl⟩ := cl.mkInj ψ zero c hc j fs k vs ord h.1 fields.length_eq h.2.1.length_eq g
    exact h

end VLean.Core.Families
