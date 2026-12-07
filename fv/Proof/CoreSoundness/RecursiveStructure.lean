import Proof.CoreSoundness.RecursiveTyping
import Proof.CoreSoundness.StructureEquality
import Proof.CoreSoundness.ProjectionLevels

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open VLean.Core.Recursive (Fact)
open ConLeche (ρ₀)

variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {facts : Fact → Prop} {ds : ProjectionRows.Declarations}

theorem ParameterPairs.length_eq {eq : Expr → Expr → Prop} {ps qs : List Expr} (h : ParameterPairs eq ps qs) :
    ps.length = qs.length := by induction h <;> simp_all

theorem comparedValues {compare : Expr → Expr → Prop} (ih : ∀ a b, compare a b → Related m n φ a b) (w : World)
    {ps qs : List Expr} (pairs : ParameterPairs compare ps qs)
    (left : ∀ a ∈ ps, Scoped w.available a) (right : ∀ b ∈ qs, Scoped w.available b) :
    DefEqListSem m.M φ w.depth (ps.map (term n w.index)) (qs.map (term n w.index)) := by
  induction pairs with
  | nil => exact DefEqList.nil_sound
  | cons h _ rest =>
    exact DefEqList.cons_sound ((opt fun ne => ih _ _ (h ne)) w (left _ (by simp)) (right _ (by simp)))
      (rest (fun a ha => left a (List.mem_cons_of_mem _ ha)) (fun b hb => right b (List.mem_cons_of_mem _ hb)))

theorem structureValue (m : EnvModel V env) (pa : ProjectionAgreement ds n env)
    (st : StructureAgreement ds n env) (ih : ∀ {f}, facts f → Motive m n φ f)
    {a b : Expr} {mode : Bool} {kind : StructureRows.EqualityKind} (h : StructureComparisonRow s ds facts kind a b mode) :
    Related m n φ a b := by
  intro w sa sb
  have optR {x y : Expr} (step : x = y ∨ Core.Recursive.Red facts x y) : Reduced m n φ x y :=
    Reduced.orEq (red := Core.Recursive.Red facts) (fun h => ih (f := .red _ _) h) step
  cases h with
  | defeq_struct _ _ ta tb c k us ps fs strict mode head ctor ia ib types fields na nb checked out =>
    obtain ⟨fam,vs,qs,step,sp,ar,levels,pairs⟩ := checked
    obtain ⟨bs,ord,ind,q,data⟩ := ctor
    obtain ⟨tbl,found,kEq,pEq,fEq,uEq⟩ := pa.tableLookup _ _ _ _ _ _ ind ord data
    obtain ⟨⟨cv,caps,hc,lp⟩,_⟩ := (m.laws.tower_ok φ).table _ _ found
    obtain ⟨_,_,_,_,cc,T,hk,lk,_⟩ := m.laws.proj_ok _ _ found
    obtain ⟨bh,ba⟩ := spineAgreement n w.index _ _ _ bs
    obtain ⟨fh,fa⟩ := spineAgreement n w.index _ _ _ sp
    rw [kEq] at hk
    let r : Reindexing := ⟨w.available,w.index,w.depth,w.below,w.ordered⟩
    have vals := StructureProof.fieldValuesWith m φ (fun {a b mode} h => ih (f := .defeq a b mode) h) r fields sa
      (fun x mem => StructureProof.spineScope bs sb (List.mem_append_right _ mem))
    have params := comparedValues (fun x y (h : ∃ mode, facts (.defeq x y mode)) => h.elim (fun mode d => ih (f := .defeq x y mode) d)) w pairs
      (fun x mem => StructureProof.spineScope bs sb (List.mem_append_left _ mem))
      (fun x mem => StructureProof.spineScope sp ((optR step).scope _ ((ih ia).1 _ sa)) mem)
    let tr := term n w.index
    let lhs := ConLeche.Expr.mkAppN (.const (n.constant k) (vs.map (level n))) ((ps ++ fs).map tr)
    have lev : (us.map (level n)).map (ConLeche.Level.eval φ) = (vs.map (level n)).map (ConLeche.Level.eval φ) := by
      rcases levels with rfl | eq
      · rfl
      · simpa only [List.map_map,Function.comp_def,readLevel] using arrayValue (fun i => φ (n.levelParam i)) eq
    have same : ProjectionLevels.view φ (tr b) = ProjectionLevels.view φ lhs := by
      have form := (ConLeche.Expr.mkAppN_getApp (tr b)).symm
      change (tr b).getAppFn = _ at bh
      change (tr b).getAppArgs = _ at ba
      rw [bh,ba] at form
      rw [form,ProjectionLevels.viewApps,ProjectionLevels.viewApps]
      have eq := congrArg (List.map numberLevel) lev
      simp only [List.map_map,Function.comp_def] at eq
      simp only [term,ProjectionLevels.view,List.map_map,Function.comp_def,eq,tr]
    apply DefEq.symm_sound
    apply ProjectionLevels.compareLeft same
    have args : lhs.getAppArgs = (ps ++ fs).map tr := by simp [lhs,ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs]
    have hn : lhs.getAppFn = .const (n.constant k) (vs.map (level n)) := by
      simp [lhs,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]
    have famSem := atFamily (g := .io) w ((ih ia).2 w sa).1 ((ih ia).1 _ sa) (optR step) sp
    apply DefEq.structEta_sound m famSem Red.refl_sound (.refl ..) hn hk _ fh hc found
      (st.etaFlag _ _ ind _ _ hc) kEq _ _ (lk.trans lp.symm) (ConLeche.isEquivList_self _) _ _
    · simp [args,pEq,fEq]
    · simp [fa,pEq,pairs.length_eq]
    · simp [lp,uEq,ar]
    · simpa [args,fa,pEq,List.map_append,tr] using params
    · simpa [args,pEq,fEq,List.map_append,tr,r] using vals
  | defeq_unit _ _ ty fam other c k q us ps strict mode lh rh ar sp ord ia step ind data ib types na nb typed out =>
    obtain ⟨tbl,found,kEq,pEq,fEq,uEq⟩ := pa.tableLookup _ _ _ _ _ _ ind ord data
    obtain ⟨fh,fa⟩ := spineAgreement n w.index _ _ _ sp
    have unit : UnitLikeSem m.M φ w.depth (term n w.index fam) := StructureProof.unitSem m fh found
      (by simp [fa,pEq]) (by simp [uEq,ar]) fEq
    have comp := (opt (φ := φ) (fun ne => ih (types ne))) w
      ((optR step).scope _ ((ih ia).1 _ sa)) ((ih ib).1 _ sb)
    intro ha hb σ oka okb wa wb nea neb
    obtain ⟨ff,lf,X⟩ := atFamily (g := .io) w ((ih ia).2 w sa).1 ((ih ia).1 _ sa) (optR step) sp ha
    obtain ⟨fo,lo,Y⟩ := ((ih ib).2 w sb).1 hb
    obtain ⟨wf,ma⟩ := ((X σ oka wa).1.of_not_forallE (not_forallE_of_getAppFn fh)).resolve_left nea
    have mem : IOMem m.M φ σ ρ₀ (term n w.index other) (eval m.M φ σ ρ₀ (term n w.index b)) := by
      by_cases fn : b.isLam = true
      · by_cases pi : other.isPi = true
        · exact (((ih (typed fn pi)).2 w sb).1 hb).2.2 σ okb |>.2
        · apply ((Y σ okb wb).1.of_not_forallE ?_).resolve_left neb
          cases other <;> simp_all [Expr.isPi,term]
      · exact ((Y σ okb wb).2 (ih nb rfl w.index (by simpa using fn) out.2.1)).resolve_left neb
    have eq := comp ff fo σ (oka.of_subset lf) (okb.of_subset lo) wf.1 mem.1.1 wf.2.ne_pt mem.1.2.ne_pt
    exact unit ff σ (oka.of_subset lf) wf _ _ ma (eq ▸ mem.2)

end VLean.Core.Recursive
