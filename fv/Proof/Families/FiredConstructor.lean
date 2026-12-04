import Proof.Families.RecursorSplit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.AdmissionSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- At positive width, decoding a major at the recursor parameters recovers
the constructor and all fields. At zero width, the parameter comparison on
non-proof values and the common parameter telescope give equal parameters. -/
theorem firedConstructor {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {D : LfpDatum V} (cl : LfpClause M D) (one : 0 < D.k) {ψ : ConLeche.Name → Nat}
    (unindexed : D.nIdx 0 = 0) {j : Nat} (ordinal : j < D.nctors 0) {ps qs fs : List V}
    (left : FitsS (D.params ψ) ps) (right : FitsS (D.params ψ) qs)
    (fields : FitsS (D.fields ψ 0 j qs (D.holes ψ qs (D.carrier ψ qs))) fs)
    (indices : ∀ params holes, D.resIdx ψ 0 j params holes fs = [])
    (major : appList (M (D.ctorName 0 j) (D.lps.map ψ)) (qs ++ fs) ∈ˢ
      appList (M (D.member 0) (D.lps.map ψ)) ps)
    (compare : appList (M (D.ctorName 0 j) (D.lps.map ψ)) (qs ++ fs) = pt → qs = ps) :
    let i := ptAt (D.u 0 ψ) (mkTower ([] : List V))
    appList (M (D.ctorName 0 j) (D.lps.map ψ)) (qs ++ fs) = D.inj ψ 0 j fs ∧
      D.HFits ψ ps (D.carrier ψ ps) i 0 j fs := by
  intro i
  have fit (as : List V) : FitsS (D.ids 0 ψ as) [] := FitsS_nil_of_len_zero _ unindexed
  have idx (as : List V) : i ∈ˢ D.idx ψ as 0 := ptAt_mkTower_mem (fit as)
  have f : D.HFits ψ qs (D.carrier ψ qs) i 0 j fs :=
    ⟨ordinal,fields,by rw [indices,unindexed]; rfl,fun _ lt => by rw [unindexed] at lt; omega⟩
  have tag := cl.ctor 0 (Nat.lt_of_lt_of_le one cl.kN) j ψ qs fs i right (idx qs) f
  refine ⟨tag,?_⟩
  by_cases zero : D.w ψ = 0
  · have eq := compare (tag.trans (cl.mkZero _ zero 0 j fs))
    exact eq ▸ f
  · have majorType := cl.leaf 0 one ψ ps [] left (fit ps)
    rw [List.append_nil] at majorType
    rw [majorType,tag] at major
    obtain ⟨k,vs,h,g⟩ := cl.carrier_case left (Nat.lt_of_lt_of_le one cl.kN) (idx ps) major
    obtain ⟨rfl,rfl⟩ := cl.mkInj _ zero 0 (Nat.lt_of_lt_of_le one cl.kN) j fs k vs ordinal h.1
      fields.length_eq h.2.1.length_eq g
    exact h

theorem comparedParameterLists {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {φ : ConLeche.Name → Nat} {rl : ConLeche.RecRule} {cv : ConLeche.ConstantVal}
    {us usj : List ConLeche.Level} {xs ys : List V} {np pre : Nat} (plain : rl.fire = .plain)
    (agree : ParamsAgree M φ cv us rl usj xs ys np pre pre) (point : ctorApp M φ rl usj ys = pt)
    (enough : np ≤ pre) {T : TeleS V np} (graded : TeleTy T)
    (fy : FitsS T (ys.take np)) (fx : FitsS T (xs.take np)) : ys.take np = xs.take np := by
  have hy : np ≤ ys.length := by have := fy.length_eq; simp at this; omega
  have hx : np ≤ xs.length := by have := fx.length_eq; simp at this; omega
  apply FitsS.eq_of_cond_getD graded fy fx
  intro i hi ly lx
  have yb : i < ys.length := by omega
  have xb : i < xs.length := by omega
  have yc := List.getElem?_eq_getElem yb
  have xc := List.getElem?_eq_getElem xb
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,if_pos hi,yc,xc,Option.getD_some] at ly lx ⊢
  simpa only [List.getD_eq_getElem?_getD,yc,xc,Option.getD_some] using
    agree.1 plain point i hi (by omega) (by simpa [List.getD_eq_getElem?_getD,yc] using ly)
      (by simpa [List.getD_eq_getElem?_getD,xc] using lx)

end VLean.Core.Families
