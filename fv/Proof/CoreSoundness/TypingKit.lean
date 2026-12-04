import Proof.CoreSoundness.Grades
import Proof.CoreSoundness.Reduction

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core ConLeche.Model ConLeche.Model.Rules
open ConLeche.Rules (Grade)
variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {e t a b : Expr} {g : Grade}

abbrev Related (m : EnvModel V env) (n : Names) (φ : ConLeche.Name → Nat) (a b : Expr) :=
  ∀ w : World, Scoped w.available a → Scoped w.available b →
    DefEqSem m.M φ w.depth (term n w.index a) (term n w.index b)

theorem opt {a b : Expr} (ih : a ≠ b → Related m n φ a b) : Related m n φ a b := by
  by_cases eq : a = b
  · subst b; exact fun _ _ _ => DefEq.refl_sound
  · exact ih eq

theorem redOr (ag : EnvironmentAgreement s n env) (w : World) (h : e = t ∨ Red s e t) :
    RedSem m.M φ w.depth (term n w.index e) (term n w.index t) := by
  rcases h with rfl | hr
  · exact Red.refl_sound
  · exact redSound m ag _ _ hr

private def canStep : Expr → Prop
  | .app .. | .letE .. | .const .. | .natLit .. => True
  | _ => False

private theorem reducible (h : Red s e t) : canStep e := by
  induction h using VLean.Core.Induction.Red.rec (motive_2 := fun _ _ _ => True) <;> first | trivial | assumption

theorem rigid {a b : ConLeche.Expr} (r : Nat → Nat) (h : e = t ∨ Red s e t)
    (pi : term n r e = .forallE a b) : e = t := by
  rcases h with eq | hr
  · exact eq
  · have := reducible hr
    cases e <;> simp_all [term, canStep]

theorem piRigid (w : World) (h : e = .pi a b ∨ Red s e (.pi a b)) :
    ∀ x y, term n w.index e = .forallE x y → term n w.index e = term n w.index (.pi a b) :=
  fun _ _ eq => congrArg (term n w.index) (rigid w.index h eq)

theorem sortRigid {l : Level} (w : World) (h : e = .sort l ∨ Red s e (.sort l)) :
    ∀ x y, term n w.index e ≠ .forallE x y := by
  intro x y he
  have eq := rigid w.index h he
  subst e; contradiction

def Typed (m : EnvModel V env) (s : Environment) (n : Names) (φ : ConLeche.Name → Nat)
    (g : Grade) (e t : Expr) : Prop :=
  ∀ w : World, Scoped w.available e →
    InferSem m.M φ g w.depth (term n w.index e) (term n w.index t) ∧
    ∀ l, (t = .sort l ∨ Red s t (.sort l)) → (level n l).eval φ = 0 →
      PropPt m.M φ w.depth (term n w.index e)

theorem asIO {x y : ConLeche.Expr} {d : Nat} (h : InferSem m.M φ g d x y) :
    InferSemIO m.M φ d x y := by
  cases g with
  | full => exact InferSemFull.toIO h
  | io => exact h

theorem ordinary (ag : EnvironmentAgreement s n env) (notPi : e.isPi = false)
    (sem : ∀ w : World, Scoped w.available e →
      InferSem m.M φ g w.depth (term n w.index e) (term n w.index t)) : Typed m s n φ g e t := by
  intro w sc
  refine ⟨sem w sc, fun l h hz => Grades.propNonPi (asIO (sem w sc)) (redOr ag w h)
    (sortRigid w h) hz ?_⟩
  intro x y; cases e <;> simp_all [Expr.isPi, term]

theorem piTyped (ag : EnvironmentAgreement s n env) {o ts tt : Expr} {d : Nat} {u v uv : Level}
    (fresh : (Expr.pi a b).fvb ≤ d) (op : Inst b [.fvar d a] 0 o)
    (ds : ts = .sort u ∨ Red s ts (.sort u)) (bs : tt = .sort v ∨ Red s tt (.sort v))
    (combine : LIMaxS u v uv) (dom : Typed m s n φ g a ts) (body : Typed m s n φ g o tt) :
    Typed m s n φ g (.pi a b) (.sort uv) := by
  intro w sc
  obtain ⟨oa, so⟩ := openAt w n op sc.2 sc.1 (Nat.max_le.mp fresh).2 (Nat.max_le.mp fresh).1
  have hb := body (w.bind d) so
  have levels : (level n uv).eval φ = (level n (.imax u v)).eval φ := by
    simpa only [readLevel] using imaxValue (fun i => φ (n.levelParam i)) combine
  have sem := Grades.piSound (g := g) levels (dom w sc.1).1 (redOr (m := m) ag w ds)
    (sortRigid w ds) (oa ▸ hb.1) (redOr (m := m) ag (w.bind d) bs) (sortRigid (w.bind d) bs)
  refine ⟨sem, fun l h hz => ?_⟩
  have eq : uv = l := by
    rcases h with eq | hr
    · exact Expr.sort.inj eq
    · exact False.elim (reducible hr)
  subst l
  have vz : (level n v).eval φ = 0 := by
    rw [levels] at hz
    simp only [level, ConLeche.Level.eval] at hz
    split at hz <;> omega
  apply Grades.propPi (asIO sem) Red.refl_sound (fun _ _ h => nomatch h) hz
  rw [← oa]
  exact hb.2 v bs vz

theorem zeroLevel (n : Names) (φ : ConLeche.Name → Nat) (u : Level) (hz : u.isZero = true) :
    (level n u).eval φ = 0 := by
  induction u <;> simp_all [Level.isZero, level, ConLeche.Level.eval]

end VLean.CoreSoundness
