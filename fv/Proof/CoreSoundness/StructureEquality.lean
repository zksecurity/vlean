import Proof.CoreSoundness.FamilyInduction
import Proof.CoreSoundness.Agreements.Structure
import Proof.CoreSoundness.Structure
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Model.Rules.UnitSound

set_option autoImplicit false
namespace VLean.CoreSoundness.StructureProof
open VLean.Core ConLeche.SetTheory ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche (ρ₀)
open ConLeche.SetModel
variable {V : Type _} [ConLeche.SetTheory V] {s : Environment} {n : Names} {env : ConLeche.Env}
variable {ds : ProjectionRows.Declarations} {φ : ConLeche.Name → Nat}

theorem spineScope {e h x : Expr} {args : List Expr} {P : Nat → Prop} (sp : Spine e h args)
    (sc : Scoped P e) (hx : x ∈ args) : Scoped P x := by
  induction sp with
  | spine_head => contradiction
  | spine_app _ _ _ _ _ ih =>
    rcases List.mem_append.mp hx with mem | last
    · exact ih sc.1 mem
    · simp only [List.mem_singleton] at last; exact last ▸ sc.2

private theorem listRefl {M : ConLeche.Name → List Nat → V} {d : Nat} (xs : List ConLeche.Expr) :
    DefEqListSem M φ d xs xs := by
  induction xs with
  | nil => exact DefEqList.nil_sound
  | cons _ _ ih => exact DefEqList.cons_sound DefEq.refl_sound ih

theorem inferFamily (m : EnvModel V env) (ag : EnvironmentAgreement s n env) (w : World)
    {e ty f : Expr} {ind : Nat} {us : List Level} {args : List Expr}
    (h : Infer s e ty) (sc : Scoped w.available e) (step : ty = f ∨ Red s ty f)
    (sp : Spine f (.const ind us) args) :
    InferSemIO m.M φ w.depth (term n w.index e) (term n w.index f) := by
  have hd := (spineAgreement n w.index _ _ _ sp).1
  have rigidTy (a b : ConLeche.Expr) : term n w.index ty ≠ .forallE a b := by
    intro ht
    have eq := rigid w.index step ht
    exact not_forallE_of_getAppFn hd a b (eq ▸ ht)
  intro fe
  obtain ⟨ft,lt,X⟩ := (inferSem (φ := φ) m ag h w sc).1 fe
  obtain ⟨ff,lf,Y⟩ := redOr (m := m) (φ := φ) ag w step ft
  refine ⟨ff,LeavesSub.trans lf lt,?_⟩
  intro σ ok wd
  rcases (X σ ok wd).1.of_not_forallE rigidTy with p | ⟨wt,mem⟩
  · rw [p]; exact IORelN.pt
  · obtain ⟨wf,eq⟩ := Y σ (ok.of_subset lt) wt.1 wt.2.ne_pt
    exact IORelN.of_mem ⟨wf,eq ▸ wt.2⟩ (eq ▸ mem)

theorem unitSem (m : EnvModel V env) {T : ConLeche.Name} {tbl : ConLeche.ProjTable}
    {us : List ConLeche.Level} {f : ConLeche.Expr} {d : Nat}
    (sp : f.getAppFn = .const T us) (found : env.findTable? T = some tbl)
    (len : f.getAppArgs.length = tbl.numParams) (arity : us.length = tbl.levelParams.length)
    (empty : tbl.numFields = 0) : UnitLikeSem m.M φ d f := by
  obtain ⟨⟨cv,caps,hc,lp⟩,law⟩ := (m.laws.tower_ok φ).table _ _ found
  have eta := (law cv caps hc us arity).1
  intro _ σ _ wt x y hx hy
  let vs := f.getAppArgs.map (eval m.M φ σ ρ₀)
  have he : f = ConLeche.Expr.mkAppN (.const T us) f.getAppArgs := by
    rw [← sp]; exact (ConLeche.Expr.mkAppN_getApp _).symm
  have ev : eval m.M φ σ ρ₀ f = appList (m.M T (lv φ us)) vs := by
    conv => lhs; rw [he,eval_mkAppN_appList,eval_const]
  have wd := wt.1
  rw [he,WD_mkAppN_iff] at wd
  have fit : FamFit (m.M T (lv φ us)) vs := ⟨wd.2.2, ev ▸ wt.2.ne_pt⟩
  have l : vs.length = tbl.numParams := by simpa [vs] using len
  have ex := eta vs x l fit (ev ▸ hx)
  have ey := eta vs y l fit (ev ▸ hy)
  simpa only [empty,etaSpine,List.range_zero,List.map_nil,List.append_nil] using ex.trans
    (by simpa only [empty,etaSpine,List.range_zero,List.map_nil,List.append_nil] using ey.symm)

theorem sound (m : EnvModel V env) (ag : EnvironmentAgreement s n env) (pa : ProjectionAgreement ds n env)
    (st : StructureAgreement ds n env) (r : Reindexing) {a b : Expr} {mode : Bool}
    {kind : StructureRows.EqualityKind} (h : StructureEquality s ds kind a b mode) (sa : Scoped r.available a) (sb : Scoped r.available b) :
    DefEqSem m.M φ r.depth (term n r.index a) (term n r.index b) := by
  let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
  cases h with
  | defeq_struct _ _ ta tb fam c k us ps fs strict mode head ctor ia ib types fields na nb step sp ar out =>
    obtain ⟨bs,ord,ind,q,data⟩ := ctor
    obtain ⟨tbl,found,kEq,pEq,fEq,uEq⟩ := pa.tableLookup _ _ _ _ _ _ ind ord data
    obtain ⟨⟨cv,caps,hc,lp⟩,_⟩ := (m.laws.tower_ok φ).table _ _ found
    obtain ⟨_,_,_,_,cc,T,hk,lk,_⟩ := m.laws.proj_ok _ _ found
    obtain ⟨bh,ba⟩ := spineAgreement n r.index _ _ _ bs
    obtain ⟨fh,fa⟩ := spineAgreement n r.index _ _ _ sp
    rw [kEq] at hk
    have vals := fieldValues m φ ag r fields sa (fun x mem => spineScope bs sb (List.mem_append_right _ mem))
    apply DefEq.symm_sound
    apply DefEq.structEta_sound m (inferFamily m ag w ia sa step sp) Red.refl_sound (.refl ..)
      bh hk _ fh hc found (st.etaFlag _ _ ind _ _ hc) kEq _ _ (lk.trans lp.symm)
      (ConLeche.isEquivList_self _) _ _
    · simp [ba,pEq,fEq]
    · simp [w,fa,pEq]
    · simp [lp,uEq,ar]
    · simpa [w,ba,fa,pEq,List.map_append] using (listRefl (ps.map (term n r.index)))
    · simpa [ba,pEq,fEq,List.map_append] using vals
  | defeq_unit _ _ ty fam other c k q us ps strict mode lh rh ar sp ord ia step ind data ib types na nb typed out =>
    obtain ⟨tbl,found,kEq,pEq,fEq,uEq⟩ := pa.tableLookup _ _ _ _ _ _ ind ord data
    obtain ⟨fh,fa⟩ := spineAgreement n r.index _ _ _ sp
    have unit : UnitLikeSem m.M φ r.depth (term n r.index fam) := unitSem m fh found
      (by simp [fa,pEq]) (by simp [uEq,ar]) fEq
    have comp := (opt (φ := φ) (fun ne => eqSem m ag (types ne))) w
      (reduceScope step (inferScope ia _ sa)) (inferScope ib _ sb)
    intro ha hb σ oka okb wa wb nea neb
    obtain ⟨ff,lf,X⟩ := inferFamily (φ := φ) m ag w ia sa step sp ha
    obtain ⟨fo,lo,Y⟩ := (inferSem (φ := φ) m ag ib w sb).1 hb
    obtain ⟨wf,ma⟩ := ((X σ oka wa).1.of_not_forallE (not_forallE_of_getAppFn fh)).resolve_left nea
    have mem : IOMem m.M φ σ ρ₀ (term n r.index other) (eval m.M φ σ ρ₀ (term n r.index b)) := by
      by_cases fn : b.isLam = true
      · by_cases pi : other.isPi = true
        · exact (((checkSem (φ := φ) m ag (typed fn pi) w sb).1 hb).2.2 σ okb).2
        · apply ((Y σ okb wb).1.of_not_forallE ?_).resolve_left neb
          cases other <;> simp_all [Expr.isPi,term]
      · exact ((Y σ okb wb).2 (neutralNormal n r.index nb (by simpa using fn) out.2.1)).resolve_left neb
    have eq := comp ff fo σ (oka.of_subset lf) (okb.of_subset lo) wf.1 mem.1.1 wf.2.ne_pt mem.1.2.ne_pt
    exact unit ff σ (oka.of_subset lf) wf _ _ ma (eq ▸ mem.2)

end VLean.CoreSoundness.StructureProof
