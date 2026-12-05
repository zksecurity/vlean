import Proof.CoreSoundness.RecursiveProjection

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.Model.Rules
open VLean.Core.Recursive (Fact BaseRow)
open ConLeche.Rules (Grade)

variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {a b e t : Expr}

def RigidHead : Expr → Prop
  | .pi .. | .sort _ => True
  | _ => False

structure Reduced (m : EnvModel V env) (n : Names) (φ : ConLeche.Name → Nat) (e t : Expr) : Prop where
  scope : ScopeResult e t
  fixed : RigidHead e → e = t
  value : ∀ w : World, Scoped w.available e → RedSem m.M φ w.depth (term n w.index e) (term n w.index t)

theorem Reduced.refl (e : Expr) : Reduced m n φ e e :=
  ⟨fun _ h => h, fun _ => rfl, fun _ _ => Red.refl_sound⟩

theorem Reduced.orEq {red : Expr → Expr → Prop}
    (ih : ∀ {a b}, red a b → Reduced m n φ a b) (h : e = t ∨ red e t) : Reduced m n φ e t := by
  rcases h with rfl | hr
  · exact .refl _
  · exact ih hr

theorem Reduced.pi {r : Nat → Nat} (h : Reduced m n φ e t) {x y : ConLeche.Expr}
    (eq : term n r e = .forallE x y) : e = t := by
  cases e <;> simp_all [term] <;> exact h.fixed trivial

theorem Reduced.toSort {l : Level} (r : Nat → Nat) (h : Reduced m n φ t (.sort l)) :
    ∀ x y, term n r t ≠ .forallE x y := by
  intro x y he
  cases h.pi he
  contradiction

def TypingValue (m : EnvModel V env) (n : Names) (φ : ConLeche.Name → Nat)
    (g : Grade) (e t : Expr) : Prop :=
  ∀ w : World, Scoped w.available e →
    InferSem m.M φ g w.depth (term n w.index e) (term n w.index t) ∧
    ∀ l, Reduced m n φ t (.sort l) → (level n l).eval φ = 0 →
      PropPt m.M φ w.depth (term n w.index e)

def Motive (m : EnvModel V env) (n : Names) (φ : ConLeche.Name → Nat) : Fact → Prop
  | .red a b => Reduced m n φ a b
  | .check e t => ScopeResult e t ∧ TypingValue m n φ .full e t
  | .infer e t => ScopeResult e t ∧ TypingValue m n φ .io e t
  | .defeq a b _ => Related m n φ a b
  | .expansion str e => e.fvb = 0 ∧ ∀ r, term n r e = ConLeche.strLitToConstructor str
  | .stuck e _ => ∀ r, e.lbr = 0 → (term n r e).ioNeutral = true
  | .normal e grade => grade = 2 → ∀ r, e.isLam = false → e.lbr = 0 → (term n r e).ioNeutral = true
  | .natSafe .. => True

theorem ordinaryType {g : Grade} (notPi : e.isPi = false) (scope : ScopeResult e t)
    (sem : ∀ w : World, Scoped w.available e →
      InferSem m.M φ g w.depth (term n w.index e) (term n w.index t)) : TypingValue m n φ g e t := by
  intro w sc
  refine ⟨sem w sc, fun l h hz => Grades.propNonPi (asIO (sem w sc)) (h.value w (scope _ sc))
    (h.toSort w.index) hz ?_⟩
  intro x y; cases e <;> simp_all [Expr.isPi, term]

theorem piType {g : Grade} {o ts tt : Expr} {d : Nat} {u v uv : Level}
    (fresh : (Expr.pi a b).fvb ≤ d) (op : Inst b [.fvar d a] 0 o)
    (ds : Reduced m n φ ts (.sort u)) (bs : Reduced m n φ tt (.sort v))
    (combine : LIMaxS u v uv) (domScope : ScopeResult a ts) (bodyScope : ScopeResult o tt)
    (dom : TypingValue m n φ g a ts) (body : TypingValue m n φ g o tt) :
    TypingValue m n φ g (.pi a b) (.sort uv) := by
  intro w sc
  obtain ⟨oa,so⟩ := openAt w n op sc.2 sc.1 (Nat.max_le.mp fresh).2 (Nat.max_le.mp fresh).1
  have hb := body (w.bind d) so
  have levels : (level n uv).eval φ = (level n (.imax u v)).eval φ := by
    simpa only [readLevel] using imaxValue (fun i => φ (n.levelParam i)) combine
  have sem := Grades.piSound (g := g) levels (dom w sc.1).1 (ds.value w (domScope _ sc.1))
    (ds.toSort w.index) (oa ▸ hb.1) (bs.value (w.bind d) (bodyScope _ so)) (bs.toSort (w.bind d).index)
  refine ⟨sem, fun l h hz => ?_⟩
  have eq := Expr.sort.inj (h.fixed trivial)
  subst l
  have vz : (level n v).eval φ = 0 := by
    rw [levels] at hz
    simp only [level,ConLeche.Level.eval] at hz
    split at hz <;> omega
  apply Grades.propPi (asIO sem) Red.refl_sound (fun _ _ h => nomatch h) hz
  rw [← oa]
  exact hb.2 v bs vz

theorem atFamily {g : Grade} (w : World) {ty f x : Expr} {c : Nat} {us : List Level} {ps : List Expr}
    (ht : InferSem m.M φ g w.depth (term n w.index x) (term n w.index ty))
    (scope : Scoped w.available ty) (step : Reduced m n φ ty f) (sp : Spine f (.const c us) ps) :
    InferSem m.M φ g w.depth (term n w.index x) (term n w.index f) := by
  have hd := (spineAgreement n w.index _ _ _ sp).1
  have rigidTy (a b : ConLeche.Expr) : term n w.index ty ≠ .forallE a b := by
    intro h
    exact not_forallE_of_getAppFn hd a b (step.pi h ▸ h)
  cases g <;> intro fx <;> obtain ⟨ft,st,X⟩ := ht fx <;> obtain ⟨ff,sf,Y⟩ := step.value w scope ft <;>
    refine ⟨ff,LeavesSub.trans sf st,?_⟩
  · intro σ ok
    obtain ⟨dx,dt,mem⟩ := X σ ok
    obtain ⟨df,eq⟩ := Y σ (ok.of_subset st) dt.1 dt.2.ne_pt
    exact ⟨dx,⟨df,eq ▸ dt.2⟩,eq ▸ mem⟩
  · intro σ ok wd
    rcases (X σ ok wd).1.of_not_forallE rigidTy with p | ⟨wt,mem⟩
    · rw [p]; exact IORelN.pt
    · obtain ⟨wf,eq⟩ := Y σ (ok.of_subset st) wt.1 wt.2.ne_pt
      exact IORelN.of_mem ⟨wf,eq ▸ wt.2⟩ (eq ▸ mem)

end VLean.Core.Recursive
