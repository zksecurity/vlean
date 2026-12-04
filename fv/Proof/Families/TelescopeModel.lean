import Proof.Families.Annotations
import Proof.Families.BinderModel
import ConLeche.Semantics.EvalClose

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private def indexing (w : World) : Reindexing :=
  ⟨w.available,w.index,w.depth,w.below,w.ordered⟩

-- Translate each binder under its own prefix, using consecutive semantic
-- indices even when the names chosen for the opening have gaps.
def binderDomains (n : Names) (w : World) : List Expr → List ConLeche.Expr
  | [] => []
  | .fvar d a :: xs => term n w.index a :: binderDomains n (w.bind d) xs
  | _ :: xs => binderDomains n w xs

theorem Opens.binderCount {annotations Γ raw shared t xs ds z}
    (h : Opens annotations Γ raw shared t xs ds z) (n : Names) (w : World) :
    (binderDomains n w xs).length = xs.length := by
  induction h generalizing w with
  | nil => rfl
  | pi _ _ _ _ _ _ _ _ _ ih => simp [binderDomains,ih]

variable {V : Type _} [ConLeche.SetTheory V] {Γ : Context} {n : Names} {env : ConLeche.Env}
variable {annotations : Nat → Option Nat} {raw : Bool} {t z : Expr} {xs ds : List Expr} {u : Level}

private theorem redScope {a b : Expr} (red : Reduces Γ a b) (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (P : Nat → Prop)
    (sa : Scoped P a) : Scoped P b := by
  rcases red with rfl | hr
  · exact sa
  · exact (CoreSoundness.Recursive.fullSound (φ := fun _ => 0) m ag.environment ag.projection
      ag.projectionBodies ag.structureEta ag.recursor ag.recursorDomain ag.recursorK
      ag.quotientLift ag.quotientInd hr).scope P sa

theorem Opens.domainFrames (h : Opens annotations Γ raw 0 t xs ds z)
    (m : EnvModel V env) (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env)
    (w : World) (sc : Scoped w.available t) (fr : Frame w.depth (term n w.index t)) :
    ∀ k a, (binderDomains n w xs)[k]? = some a → Frame (w.depth + k) a := by
  generalize hs : 0 = shared at h
  induction h generalizing w with
  | nil => simp [binderDomains]
  | @pi t A X B body z d shared xs ds head strip cv typed fresh _ _ inst _ ih =>
    subst shared
    have reduce : Reduces Γ t (.pi A B) := head.imp_right And.right
    have sp := redScope reduce m ag w.available sc
    have fp : Frame w.depth (term n w.index (.pi A B)) := by
      rcases reduce with rfl | red
      · exact fr
      · exact ((soundness V Γ.1 Γ.2 n env m (fun _ => 0) ag (indexing w)).1 _ _ red sc fr).1
    obtain ⟨fa,wb,bb,lb,_⟩ := Frame.binder (Or.inr rfl) fp
    obtain ⟨sx,fx,_⟩ := (strip rfl).context w n sp.1 fa
    have fxBound : X.fvb ≤ d := (strip rfl).subexpression (fun e => e.fvb ≤ d)
      (fun _ _ h => (Nat.max_le.mp h).1) (fun _ _ h => (Nat.max_le.mp h).2) (Nat.max_le.mp fresh.2).1
    obtain ⟨bodyEq,bodyScope⟩ := openAt (n := n) w inst sp.2 sx (Nat.max_le.mp fresh.2).2 fxBound
    rintro (_|k) a ha
    · obtain rfl := Option.some.inj ha
      exact fx
    · have frame : Frame (w.bind d).depth (term n (w.bind d).index body) := by
        rw [bodyEq]; exact Frame.open fx wb bb lb
      rw [show w.depth + (k+1) = (w.bind d).depth+k by change _ = w.depth+1+k; omega]
      exact ih (w.bind d) bodyScope frame rfl k a ha

theorem Opens.formerValue (h : Opens annotations Γ raw 0 t xs ds z) (endSort : Reduces Γ z (.sort u))
    (m : EnvModel V env) (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env)
    (φ : ConLeche.Name → Nat) (w : World) (σ : Nat → V) (sc : Scoped w.available t)
    (fr : Frame w.depth (term n w.index t)) (ok : FvarsOk m.M φ σ (term n w.index t))
    (wt : WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n w.index t)) :
    eval m.M φ σ ConLeche.ρ₀ (term n w.index t) =
      piTele (openTele m.M φ ConLeche.ρ₀ σ w.depth (binderDomains n w xs))
        (fun _ => univ ((level n u).eval φ)) := by
  generalize hs : 0 = shared at h
  induction h generalizing w σ with
  | nil =>
    exact (endSort.readType (r := indexing w) m ag sc fr ok wt).2.2.2
  | @pi t A X B body z d shared xs ds head strip cv typed fresh _ _ inst _ ih =>
    subst shared
    have reduce : Reduces Γ t (.pi A B) := head.imp_right And.right
    obtain ⟨fp,op,wp,et⟩ := reduce.readType (r := indexing w) m ag sc fr ok wt
    have sp := redScope reduce m ag w.available sc
    obtain ⟨fa,wb,bb,lb,la,leaves⟩ := Frame.binder (Or.inr rfl) fp
    obtain ⟨sx,fx,sub⟩ := (strip rfl).context w n sp.1 fa
    have ox := (op.of_subset la).of_subset sub
    have dom := (WD_forallE m.M φ σ ConLeche.ρ₀ _ _).mp wp.1
    obtain ⟨wx,ea⟩ := typedAnnotation (r := indexing w) cv typed m ag sp.1 sx fa fx
      (op.of_subset la) ox ⟨dom.1,dom.2.1⟩
    have fvb : B.fvb ≤ d := (Nat.max_le.mp fresh.2).2
    have fxBound : X.fvb ≤ d := (strip rfl).subexpression (fun e => e.fvb ≤ d)
      (fun _ _ h => (Nat.max_le.mp h).1) (fun _ _ h => (Nat.max_le.mp h).2) (Nat.max_le.mp fresh.2).1
    obtain ⟨bodyEq,bodyScope⟩ := openAt (n := n) w inst sp.2 sx fvb fxBound
    dsimp only [indexing] at et ea
    rw [et]
    simp only [term,ConLeche.Sem.eval_forallE,binderDomains,openTele,piTele_cons]
    rw [ea]
    apply piV_congr
    intro val fit
    have atVal := (WD_forallE m.M φ σ ConLeche.ρ₀ _ _).mp wp.1
    have inA := ea.symm ▸ fit
    let after := setF σ w.depth val
    have fitBody : FvarsOk m.M φ after (term n (w.bind d).index body) := by
      rw [bodyEq]
      exact FvarsOk.open ox (op.of_subset leaves) fx.1 wb fit wx
    have frame : Frame (w.bind d).depth (term n (w.bind d).index body) := by
      rw [bodyEq]
      exact Frame.open fx wb bb lb
    have ev := eval_open (M := m.M) (φ := φ) (σ := σ) (ty := term n w.index X) wb.fvarsBelow val ConLeche.ρ₀
    have formed : WellDenotedTy m.M φ after ConLeche.ρ₀ (term n (w.bind d).index body) := by
      rw [bodyEq]
      exact ⟨(WD_open (M := m.M) (φ := φ) (σ := σ) (ty := term n w.index X) wb.fvarsBelow val ConLeche.ρ₀).mpr (atVal.2.2.1 val inA),ev.symm ▸ atVal.2.2.2 val inA⟩
    dsimp only [indexing] at ev
    rw [← ev,← bodyEq]
    exact ih endSort (w.bind d) after bodyScope frame fitBody formed rfl

end VLean.Core.Families
