import Proof.CoreSoundness.Reduction
import ConLeche.Model.Rules.InferSoundG

set_option autoImplicit false
namespace VLean.CoreSoundness.ProjectionLevels
open ConLeche.Model ConLeche.Model.Rules ConLeche.Sem

-- Normalize universe values outside free-variable annotations. A substituted parameter
-- keeps its original leaf, even when its annotation contains reducible level expressions.
def view (φ : ConLeche.Name → Nat) : ConLeche.Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .fvar i t => .fvar i t
  | .sort u => .sort (numberLevel (u.eval φ))
  | .const n us => .const n (us.map (fun u => numberLevel (u.eval φ)))
  | .app f x => .app (view φ f) (view φ x)
  | .lam a b => .lam (view φ a) (view φ b)
  | .forallE a b => .forallE (view φ a) (view φ b)
  | .letE t v b => .letE (view φ t) (view φ v) (view φ b)
  | .proj n i t => .proj n i (view φ t)
  | .lit l => .lit l

variable {φ : ConLeche.Name → Nat}
theorem closed {e : ConLeche.Expr} (h : e.hasFvar = false) : view φ e = atAssignment φ e := by
  induction e <;> simp_all [ConLeche.Expr.hasFvar, view, atAssignment]

private theorem hasFvar (e : ConLeche.Expr) : (atAssignment φ e).hasFvar = e.hasFvar := by
  induction e <;> simp_all [atAssignment,ConLeche.Expr.hasFvar]

theorem template {a b : ConLeche.Expr} (h : a.hasFvar = false) (same : atAssignment φ a = atAssignment φ b) :
    view φ a = view φ b := by
  have hb : b.hasFvar = false := by rw [← hasFvar (φ := φ) b,← same,hasFvar,h]
  rw [closed h,closed hb,same]

theorem translatedClosed (n : Names) (r : Nat → Nat) (e : VLean.Expr) (h : e.fvb = 0) :
    (term n r e).hasFvar = false := by
  induction e <;> simp_all [VLean.Expr.fvb,term,ConLeche.Expr.hasFvar]

private theorem instantiate (e v : ConLeche.Expr) (d : Nat) :
    view φ (e.instantiate1 v d) = (view φ e).instantiate1 (view φ v) d := by
  induction e generalizing d <;> simp_all [ConLeche.Expr.instantiate1, view]
  split <;> first | rfl | skip
  split <;> rfl

theorem residual {e e' a b : ConLeche.Expr} {args : List ConLeche.Expr}
    (eq : view φ e = view φ e') (h : ConLeche.piResidual e args = some (.forallE a b)) :
    ∃ a' b', ConLeche.piResidual e' args = some (.forallE a' b') ∧ view φ a = view φ a' := by
  induction args generalizing e e' with
  | nil =>
    simp only [ConLeche.piResidual, Option.some.injEq] at h
    subst e
    cases e' <;> simp_all [view, ConLeche.piResidual]
  | cons x xs ih =>
    cases e <;> simp only [ConLeche.piResidual, reduceCtorEq] at h
    cases e' <;> simp only [view, reduceCtorEq, ConLeche.Expr.forallE.injEq] at eq
    exact ih (by rw [instantiate,instantiate,eq.2]) h

private theorem wscoped (e : ConLeche.Expr) (d : Nat) :
    (view φ e).WScoped d ↔ e.WScoped d := by
  induction e generalizing d <;> simp_all [ConLeche.Expr.WScoped,view]

private theorem bounded (e : ConLeche.Expr) (d : Nat) :
    (view φ e).looseBVarsBounded d = e.looseBVarsBounded d := by
  induction e generalizing d <;> simp_all [ConLeche.Expr.looseBVarsBounded,view]

private theorem leaves (e : ConLeche.Expr) : (view φ e).fvarLeaves = e.fvarLeaves := by
  induction e <;> simp_all [ConLeche.Expr.fvarLeaves,view]

private theorem frame (e : ConLeche.Expr) (d : Nat) : Frame d (view φ e) ↔ Frame d e := by
  simp [Frame,ConLeche.Expr.LeavesBounded, wscoped,bounded,leaves]

variable {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}

private theorem levelValue (u : Nat) : (numberLevel u).eval φ = u := by
  induction u <;> simp_all [numberLevel,ConLeche.Level.eval]

private theorem value (e : ConLeche.Expr) (σ ρ : Nat → V) :
    eval M φ σ ρ (view φ e) = eval M φ σ ρ e := by
  induction e generalizing ρ <;> simp_all [view,eval,levelValue,List.map_map,Function.comp_def]

private theorem denoted (e : ConLeche.Expr) (σ ρ : Nat → V) :
    WellDenoted M φ σ ρ (view φ e) ↔ WellDenoted M φ σ ρ e := by
  induction e generalizing ρ <;> simp_all [WellDenoted,view,value]

-- The subject is a projection, so the io-grade result supplies point-or-membership.
theorem transfer {g : ConLeche.Rules.Grade} {d : Nat} {n : ConLeche.Name} {i : Nat}
    {x t u : ConLeche.Expr} (h : InferSem M φ g d (.proj n i x) t)
    (same : Frame d (.proj n i x) → view φ t = view φ u) :
    InferSem M φ g d (.proj n i x) u := by
  have move (f : Frame d (.proj n i x)) :
      (Frame d t ↔ Frame d u) ∧ t.fvarLeaves = u.fvarLeaves ∧
        ∀ σ ρ : Nat → V, eval M φ σ ρ t = eval M φ σ ρ u ∧
          (WellDenotedTy M φ σ ρ t ↔ WellDenotedTy M φ σ ρ u) := by
    have eq := same f
    refine ⟨(frame t d).symm.trans (eq ▸ frame u d),
      (leaves t).symm.trans ((congrArg ConLeche.Expr.fvarLeaves eq).trans (leaves u)),?_⟩
    intro σ ρ
    have ev := (value (M := M) (φ := φ) t σ ρ).symm.trans (eq ▸ value u σ ρ)
    exact ⟨ev,and_congr ((denoted t σ ρ).symm.trans (eq ▸ denoted u σ ρ)) (by rw [ev])⟩
  cases g <;> intro f <;> obtain ⟨fr,sub,sem⟩ := h f <;> obtain ⟨ft,ls,semEq⟩ := move f <;>
    refine ⟨ft.mp fr,fun l hl => sub l (ls ▸ hl),?_⟩
  · intro σ ok
    obtain ⟨wd,dt,mem⟩ := sem σ ok
    exact ⟨wd,(semEq σ _).2.mp dt,(semEq σ _).1 ▸ mem⟩
  · intro σ ok wd
    rcases (sem σ ok wd).2 rfl with pt | ⟨dt,mem⟩
    · rw [pt]; exact IORelN.pt
    · exact IORelN.of_mem ((semEq σ _).2.mp dt) ((semEq σ _).1 ▸ mem)

theorem viewApps (f : ConLeche.Expr) (xs : List ConLeche.Expr) :
    view φ (f.mkAppN xs) = (view φ f).mkAppN (xs.map (view φ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem compareLeft {a a' b : ConLeche.Expr} {d : Nat} (same : view φ a = view φ a')
    (h : DefEqSem M φ d a' b) : DefEqSem M φ d a b := by
  intro fa fb σ oka okb wa wb na nb
  have fr := (frame (φ := φ) a d).mpr fa
  rw [same] at fr
  have ls := (leaves (φ := φ) a).symm.trans ((congrArg ConLeche.Expr.fvarLeaves same).trans (leaves a'))
  have ev := (value (φ := φ) (M := M) a σ ConLeche.ρ₀).symm.trans (same ▸ value a' σ _)
  have wd := (denoted (φ := φ) a σ ConLeche.ρ₀).mpr wa
  rw [same] at wd
  exact ev.trans (h ((frame a' d).mp fr) fb σ (fun l hl => oka l (ls ▸ hl)) okb
    ((denoted _ _ _).mp wd) wb (ev ▸ na) nb)

theorem sameReduction {a b : ConLeche.Expr} {d : Nat} (h : view φ a = view φ b) : RedSem M φ d a b := by
  intro fa
  have fr := (frame (φ := φ) a d).mpr fa
  rw [h] at fr
  have ls := (leaves (φ := φ) a).symm.trans ((congrArg ConLeche.Expr.fvarLeaves h).trans (leaves b))
  refine ⟨(frame b d).mp fr,fun _ hl => ls ▸ hl,?_⟩
  intro σ _ wa _
  have wd := (denoted (φ := φ) a σ ConLeche.ρ₀).mpr wa
  rw [h] at wd
  exact ⟨(denoted _ _ _).mp wd,(value a σ ConLeche.ρ₀).symm.trans (h ▸ value b σ _)⟩

end VLean.CoreSoundness.ProjectionLevels
