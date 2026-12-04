import Spec.CoreSoundness.RecursorEta
import Proof.CoreSoundness.StructureEquality
import ConLeche.Model.Rules.IotaSound

set_option autoImplicit false
namespace VLean.CoreSoundness.EtaProof
open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetTheory ConLeche.SetModel
open ConLeche (ρ₀ σ₀)
open ConLeche.SetTheory.Tower (FitsS)

-- The tower argument of con-leche's Red.rescueEta_sound uses the structure table;
-- it does not depend on the surrounding recursor having a singleton rule list.
private theorem restore {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {φ : ConLeche.Name → Nat} {d : Nat} {major tmaj : ConLeche.Expr}
    {T : ConLeche.Name} {ust : List ConLeche.Level} {cvT cvj : ConLeche.ConstantVal}
    {caps : ConLeche.IndCaps} {tbl : ConLeche.ProjTable} {iT : ConLeche.Name}
    (htm : InferSemIO m.M φ d major tmaj) (hthead : tmaj.getAppFn = .const T ust)
    (hlen : tmaj.getAppArgs.length = tbl.numParams) (htbl : env.findTable? T = some tbl)
    (hind : env.find? T = some (.indInfo cvT caps)) (hcapseta : caps.eta = true)
    (hlv : ust.length = cvT.levelParams.length) (hlpsE : cvj.levelParams = cvT.levelParams)
    (hfC : env.find? tbl.ctor = some (.ctorInfo cvj tbl.numParams tbl.numFields iT)) :
    RedSem m.M φ d major (ConLeche.Expr.mkAppN (.const tbl.ctor ust)
      (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields)) := by
  intro hfM
  obtain ⟨ft,lt,X⟩ := htm hfM
  have framed (x : ConLeche.Expr) (hx : x ∈ ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields) :
      Frame d x ∧ LeavesSub x major := by
    rcases List.mem_append.mp hx with mem | mem
    · have h := Frame.spine ft x mem
      exact ⟨h.1,LeavesSub.trans h.2 lt⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      refine ⟨⟨by simpa only [ConLeche.Expr.WScoped] using hfM.1,hfM.2.1,?_⟩,?_⟩
      · intro l hl; exact hfM.2.2 l (by simpa only [ConLeche.Expr.fvarLeaves] using hl)
      · intro l hl; simpa only [ConLeche.Expr.fvarLeaves] using hl
  have constFr := frame_atom (d := d) (e := ConLeche.Expr.const tbl.ctor ust)
    (by simp [ConLeche.Expr.fvarLeaves]) (by simp [ConLeche.Expr.WScoped]) rfl
  refine ⟨Frame.mkAppN constFr.1 (fun _ hx => (framed _ hx).1),?_,?_⟩
  · intro l hl
    rcases ConLeche.fvarLeaves_mkAppN hl with bad | ⟨x,hx,h⟩
    · exact constFr.2 _ l bad
    · exact (framed x hx).2 l h
  intro σ hσ hg hne
  obtain ⟨hokTm,hmemM0⟩ := ((X σ hσ hg).1.of_not_forallE (not_forallE_of_getAppFn hthead)).resolve_left hne
  have hwe : tmaj = ConLeche.Expr.mkAppN (.const T ust) tmaj.getAppArgs := by
    rw [← hthead]; exact (ConLeche.Expr.mkAppN_getApp tmaj).symm
  have hevW : eval m.M φ σ ρ₀ tmaj =
      appList (m.M T (lv φ ust)) (tmaj.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    conv => lhs; rw [hwe,eval_mkAppN_appList,eval_const]
  have hokW' := hokTm.1
  rw [hwe, WD_mkAppN_iff] at hokW'
  obtain ⟨-, hwtargs, hspW⟩ := hokW'
  rw [eval_const] at hspW
  obtain ⟨tvs, htvs⟩ : ∃ l, l = tmaj.getAppArgs.map (eval m.M φ σ ρ₀) := ⟨_, rfl⟩
  rw [← htvs] at hevW hspW
  have hneW : eval m.M φ σ ρ₀ tmaj ≠ pt := hokTm.2.ne_pt
  have hfam : FamFit (m.M T (lv φ ust)) tvs := ⟨hspW, hevW ▸ hneW⟩
  have hlenT : tvs.length = tbl.numParams := by rw [htvs, List.length_map, hlen]
  have hmemFam : eval m.M φ σ ρ₀ major ∈ˢ appList (m.M T (lv φ ust)) tvs := by
    rw [← hevW]; exact hmemM0
  -- the η and coherence laws
  obtain ⟨⟨cvT', capsT', hfT', hlpsT'⟩, hetaL⟩ := (m.laws.tower_ok φ).table T tbl htbl
  obtain ⟨rfl, rfl⟩ : cvT = cvT' ∧ caps = capsT' := by
    rw [hind] at hfT'
    exact ConLeche.ConstantInfo.indInfo.inj (Option.some.inj hfT')
  obtain ⟨hlaw, hcoh⟩ := hetaL cvT caps hind ust (by rw [← hlpsT']; exact hlv)
  have hbη := hlaw tvs _ hlenT hfam hmemFam
  have hfitC := hcoh hcapseta cvj tbl.numParams tbl.numFields iT hfC tvs _ hlenT hfam hmemFam hne
  -- the fabricated spine's values
  have hprojv : (ConLeche.etaProjs T major tbl.numFields).map (eval m.M φ σ ρ₀) =
      (List.range tbl.numFields).map fun j =>
        ConLeche.SetTheory.Tower.projS (j + 1) (eval m.M φ σ ρ₀ major) := by
    simp only [ConLeche.etaProjs, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, eval_proj, field_eq_projS]
  have hfabv : (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields).map
      (eval m.M φ σ ρ₀) = etaSpine tbl.numFields tvs (eval m.M φ σ ρ₀ major) := by
    rw [ConLeche.etaFabArgsE, List.map_append, hprojv, ← htvs]; rfl
  -- the fabrication is graded: its spine fits the constructor's telescope
  have hlvc : ust.length =
      (ConLeche.ConstantInfo.ctorInfo cvj tbl.numParams tbl.numFields iT).toConstantVal.levelParams.length := by
    show ust.length = cvj.levelParams.length
    rw [hlpsE]; exact hlv
  obtain ⟨hwTC, hmemC⟩ := m.const_at hfC hlvc φ σ ρ₀
  have hnfC : (cvj.type.instantiateLevelParams cvj.levelParams ust).hasFvar = false :=
    (storedType_closed m.wf hfC ust).1
  have hfit : FitsS (evalTele m.M φ σ
      (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields).length ρ₀
      (cvj.type.instantiateLevelParams cvj.levelParams ust))
      ((ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields).map
        (eval m.M φ σ ρ₀)) := by
    have hl : (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields).length =
        (etaSpine tbl.numFields tvs (eval m.M φ σ ρ₀ major)).length := by
      rw [← hfabv, List.length_map]
    rw [evalTele_fvar_irrel σ σ₀ _ _ hnfC, hfabv, hl]
    exact hfitC
  have hstrip := stripPis_of_fits _ ρ₀ hfit
  have hwargs : ∀ x ∈ ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields,
      WellDenoted m.M φ σ ρ₀ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hwtargs x hx
    · simp only [ConLeche.etaProjs, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [WD_proj]
      refine ⟨hg, ?_⟩
      obtain ⟨-, -, -, ⟨cvTj, capsTj, hfTj, hlpsTj⟩, cvCj, iTj, -, -, hlawj⟩ :=
        (m.laws.tower_ok φ).entry T j (tbl.entry j) (ConLeche.Env.findProj?_of_table htbl hj)
      rw [hind] at hfTj
      obtain ⟨hcvTj, -⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj hfTj)
      rw [← hcvTj] at hlpsTj
      obtain ⟨hA, -⟩ := hlawj ust (by rw [← hlpsTj]; exact hlv)
      exact (hA tvs _ (by rw [hlenT]; rfl) hspW (hevW ▸ hneW) hmemFam (Or.inr hne)).1
  obtain ⟨hgF, -⟩ := WD_mkAppN_of_fit _ hstrip hwTC.1 (by simp) hwargs hmemC hfit
  refine ⟨hgF, ?_⟩
  rw [eval_mkAppN_appList, hfabv, eval_const]
  exact hbη

theorem sound {V : Type _} [ConLeche.SetTheory V] {s : Environment} {n : Names} {env : ConLeche.Env}
    {ds : ProjectionRows.Declarations} {φ : ConLeche.Name → Nat} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (pa : ProjectionAgreement ds n env) (sa : StructureAgreement ds n env)
    (w : World) {a b : Expr} (h : EtaFabrication s ds a b) (scope : Scoped w.available a) :
    RedSem m.M φ w.depth (term n w.index a) (term n w.index b) := by
  cases h with
  | eta_major ty f c k us ps fs ctor head it step fields _ ar =>
    obtain ⟨sp,ord,ind,q,cd⟩ := ctor
    obtain ⟨tbl,found,kEq,pEq,fEq,uEq⟩ := pa.tableLookup _ _ _ _ _ _ ind ord cd
    obtain ⟨⟨cv,caps,hc,lp⟩,_⟩ := (m.laws.tower_ok φ).table _ _ found
    obtain ⟨_,_,_,_,cc,T,hk,lk,_⟩ := m.laws.proj_ok _ _ found
    obtain ⟨fh,fa⟩ := spineAgreement n w.index _ _ _ head
    obtain ⟨bh,ba⟩ := spineAgreement n w.index _ _ _ sp
    have form := (ConLeche.Expr.mkAppN_getApp (term n w.index b)).symm
    rw [bh,ba,List.map_append,StructureProof.exactFields n w.index fields] at form
    have result := restore (φ := φ) m (StructureProof.inferFamily m ag w it scope step head) fh
      (by simp [fa,pEq]) found hc (sa.etaFlag _ _ ind _ _ hc) (by simp [lp,uEq,ar]) (lk.trans lp.symm) hk
    rw [form]
    simpa [kEq,fa,fEq,ConLeche.etaFabArgsE,term] using result

end VLean.CoreSoundness.EtaProof
