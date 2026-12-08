import Proof.CoreSoundness.RecursiveStructure
import Proof.CoreSoundness.RecursiveReduction
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open VLean.Core.Recursive (Fact BaseRow Derivation)
open ConLeche.Rules (Grade)

variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {facts : Fact → Prop} {ds : ProjectionRows.Declarations}

private theorem base (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (ih : ∀ {f}, facts f → Motive m n φ f) {f : Fact} (r : BaseRow s facts f) :
    Motive m n φ f := by
  cases f with
  | check => exact checkRow m ag @ih r
  | infer => exact inferRow m ag @ih r
  | defeq => exact defeqRow m ag @ih r
  | red a b =>
    refine ⟨reductionScope r (fun h => (ih h).scope),?_,
      fun w => reductionValue m ag w r (fun h => (ih h).scope) (fun h => (ih h).value w)⟩
    intro rigid
    cases r with
    | red_trans _ _ _ a b _ =>
      have same := (ih a).fixed rigid
      exact same.trans ((ih b).fixed (same ▸ rigid))
    | _ => contradiction
  | natSafe => trivial
  | expansion =>
    cases r with
    | string_expand str list t c prov chars head _ =>
      exact ⟨by simpa [Expr.fvb] using stringListClosed chars,fun r => expandedListTerm ag r chars head⟩
  | stuck =>
    intro idx cl
    cases r with
    | stuck_succ => rfl
    | stuck_fvar _ _ _ _ _ sp | stuck_const _ _ _ _ _ sp _ | stuck_proj _ _ _ _ _ _ _ sp _ _ _ _ =>
      exact neutral n idx (spineAgreement n idx _ _ _ sp).1 rfl cl
    | stuck_quot => exact neutral n idx (spineAgreement n idx _ (.const _ _) _ (by assumption)).1 rfl cl
  | normal e grade =>
    rintro rfl idx nl cl
    cases r with
    | normal_stuck _ _ _ _ st => exact (ih st) idx cl
    | normal_partial_quot | normal_partial_rec =>
      exact neutral n idx (spineAgreement n idx _ (.const _ _) _ (by assumption)).1 rfl cl
    | normal_shape _ _ _ sh => exact neutralNormal n idx (.normal_shape _ _ (.inr rfl) sh) nl cl

private theorem fieldScope {c i : Nat} {a b : Expr} (row : CheckedField ds c i a b) : ScopeResult a b := by
  obtain ⟨k,np,nf,q,rf,us,args,_,_,_,sp,get,_⟩ := fieldView.mp row
  obtain ⟨lt,atIdx⟩ := List.getElem?_eq_some_iff.mp (lookupExpr get)
  exact fun _ sc => StructureProof.spineScope sp sc (atIdx ▸ List.getElem_mem lt)

private theorem reduceProjection (pa : ProjectionAgreement ds n env)
    (ih : ∀ {f}, facts f → Motive m n φ f) {a b : Expr}
    {kind : ProjectionRows.ReductionKind} (h : ProjectionReductionRow ds facts kind a b) : Reduced m n φ a b := by
  have optR {x y : Expr} (step : x = y ∨ Core.Recursive.Red facts x y) : Reduced m n φ x y :=
    Reduced.orEq (red := Core.Recursive.Red facts) (fun h => ih (f := .red _ _) h) step
  cases h with
  | red_proj c i x maj out step field _ =>
    exact ⟨fun P sc => fieldScope field _ ((optR step).scope P sc),fun h => False.elim h,
      fun w sc => Red.trans_sound (Red.projArg_sound ((optR step).value w sc)) (ProjectionProof.field m pa _ _ _ _ _ _ field)⟩
  | red_proj_string c i x exp maj out str lit expand step field _ =>
    have closed : ∀ P, Scoped P exp := fun _ => closedScope _ (ih expand).1
    refine ⟨fun P _ => fieldScope field _ ((optR step).scope P (closed _)),fun h => False.elim h,?_⟩
    intro w sc
    have convert : RedSem m.M φ w.depth (term n w.index (.strLit str)) (term n w.index exp) := by
      rw [(ih expand).2]; exact Red.strLit_soundU.cond
    exact Red.trans_sound (Red.projArg_sound (Red.trans_sound ((optR lit).value w sc)
      (Red.trans_sound convert ((optR step).value w (closed _))))) (ProjectionProof.field m pa _ _ _ _ _ _ field)

private theorem typeProjection {g : Grade} {typing : Expr → Expr → Prop} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (pa : ProjectionAgreement ds n env) (ba : ProjectionBodiesAgree ds n env)
    (ih : ∀ {f}, facts f → Motive m n φ f)
    (typed : ∀ {x t}, typing x t → ScopeResult x t ∧ TypingValue m n φ g x t)
    {c i : Nat} {x out : Expr} (row : ProjectionType s ds typing (Core.Recursive.Infer facts)
      (Core.Recursive.Red facts) c i x out) :
    ScopeResult (.proj c i x) out ∧ TypingValue m n φ g (.proj c i x) out := by
  have optR {x y : Expr} (step : x = y ∨ Core.Recursive.Red facts x y) : Reduced m n φ x y :=
    Reduced.orEq (red := Core.Recursive.Red facts) (fun h => ih (f := .red _ _) h) step
  have scope := projectionTypeScope row (fun _ _ h => (typed h).1) (fun _ _ h => (ih h).scope)
  refine ⟨scope,ordinaryType rfl scope ?_⟩
  intro w sc
  apply ProjectionProof.typeRow m ag pa ba w row
    (fun h step sp => atFamily w ((typed h).2 w sc).1 ((typed h).1 _ sc) (optR step) sp)
  rintro a d ⟨t,u,it,step,hz⟩ sa σ frame ok wd
  let v : World := ⟨fun i => i < d,id,d,fun _ h => h,fun _ _ _ _ h => h⟩
  obtain ⟨ft,ls,sem⟩ := ((ih it).2 v sa).1 frame
  rcases (sem σ ok wd.1).1.of_not_forallE ((optR step).toSort v.index) with pt | ⟨wt,mem⟩
  · exact False.elim (wd.2.ne_pt pt)
  · obtain ⟨_,_,re⟩ := (optR step).value v ((ih it).1 _ sa) ft
    obtain ⟨_,eq⟩ := re σ (ok.of_subset ls) wt.1 wt.2.ne_pt
    rw [eq,show term n v.index (.sort u) = .sort (level n u) from rfl,eval_sort,zeroLevel n φ u hz] at mem
    exact mem

theorem soundRow (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (pa : ProjectionAgreement ds n env) (ba : ProjectionBodiesAgree ds n env)
    (st : StructureAgreement ds n env) {f : Fact} (row : CoreRow s ds facts f) (ih : ∀ i, facts i → Motive m n φ i) : Motive m n φ f := by
  cases row with
  | base r => exact base m ag (fun h => ih _ h) r
  | structureEq h => exact structureValue m pa st (fun h => ih _ h) h
  | reduce r => exact reduceProjection pa (fun h => ih _ h) r
  | check_proj _ _ _ _ row _ => exact typeProjection m ag pa ba (fun h => ih _ h) (fun h => ih (.check _ _) h) row
  | infer_proj _ _ _ _ row _ => exact typeProjection m ag pa ba (fun h => ih _ h) (fun h => ih (.infer _ _) h) row

theorem sound (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (pa : ProjectionAgreement ds n env) (ba : ProjectionBodiesAgree ds n env)
    (st : StructureAgreement ds n env) {f : Fact} (proof : CoreTree s ds f) : Motive m n φ f := by
  induction proof with
  | step inputs row premises ih =>
    exact soundRow m ag pa ba st row ih

def Claims (V : Type _) [ConLeche.SetTheory V] (source : Environment) (ds : ProjectionRows.Declarations)
    (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (r : Reindexing) : Prop :=
  let tr := term names r.index
  (∀ a b, CoreTree source ds (.red a b) → Scoped r.available a →
    ConLeche.Model.Rules.RedSem m.M φ r.depth (tr a) (tr b)) ∧
  (∀ a b mode, CoreTree source ds (.defeq a b mode) → Scoped r.available a → Scoped r.available b →
    ConLeche.Model.Rules.DefEqSem m.M φ r.depth (tr a) (tr b)) ∧
  (∀ a t, CoreTree source ds (.check a t) → Scoped r.available a →
    ConLeche.Model.Rules.InferSemFull m.M φ r.depth (tr a) (tr t)) ∧
  (∀ a t, CoreTree source ds (.infer a t) → Scoped r.available a →
    ConLeche.Model.Rules.InferSemIO m.M φ r.depth (tr a) (tr t))

theorem claims (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (pa : ProjectionAgreement ds n env) (ba : ProjectionBodiesAgree ds n env) (st : StructureAgreement ds n env) (r : Reindexing) :
    Claims V s ds n env m φ r := by
  let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
  exact ⟨fun _ _ h => (sound m ag pa ba st h).value w,
    fun _ _ _ h => sound m ag pa ba st h w, fun _ _ h sc => ((sound m ag pa ba st h).2 w sc).1,
    fun _ _ h sc => ((sound m ag pa ba st h).2 w sc).1⟩

end VLean.Core.Recursive
