import Proof.CoreSoundness.TypingKit

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core ConLeche.Model ConLeche.Model.Rules

private theorem emptySpine {e h : Expr} (sp : Spine e h []) : e = h := by
  generalize he : ([] : List Expr) = xs at sp
  cases sp <;> simp_all

theorem neutralNormal {s : Environment} {e : Expr} (n : Names) (r : Nat → Nat)
    (norm : Normal s e 2) (nl : e.isLam = false) (cl : e.lbr = 0) : (term n r e).ioNeutral = true := by
  cases norm with
  | normal_partial_quot =>
    exact neutral n r (spineAgreement n r _ (.const _ _) _ (by assumption)).1 rfl cl
  | normal_partial_rec =>
    exact neutral n r (spineAgreement n r _ (.const _ _) _ (by assumption)).1 rfl cl
  | normal_stuck =>
    rename_i flag st mode
    cases st with
    | stuck_succ => rfl
    | stuck_quot =>
      exact neutral n r (spineAgreement n r _ (.const _ _) _ (by assumption)).1 rfl cl
    | stuck_proj _ _ _ _ _ _ _ sp _ _ _ _ =>
      exact neutral n r (spineAgreement n r _ _ _ sp).1 rfl cl
    | stuck_fvar _ _ _ _ _ sp | stuck_const _ _ _ _ _ sp _ =>
      exact neutral n r (spineAgreement n r _ _ _ sp).1 rfl cl
  | normal_shape =>
    have sh : Shape s e := by assumption
    cases sh with
    | shape_const _ _ _ sp _ _ _ => exact neutral n r (spineAgreement n r _ _ _ sp).1 rfl cl
    | shape_other head xs sp ok =>
      apply neutral n r (spineAgreement n r _ _ _ sp).1 _ cl
      cases head <;> simp_all [otherHead, etaHead]
      subst xs
      cases emptySpine sp
      contradiction

variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {s : Environment}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {a a' s₁ t s' t' : Expr} {d : Nat}

theorem piEq (dom : Related m n φ a a')
    (fl : (Expr.pi a s₁).fvb ≤ d) (fr : (Expr.pi a' t).fvb ≤ d)
    (hs : Inst s₁ [.fvar d a] 0 s') (ht : Inst t [.fvar d a] 0 t') (body : Related m n φ s' t') :
    Related m n φ (.pi a s₁) (.pi a' t) := by
  intro w sl sr
  obtain ⟨fa,fs⟩ := Nat.max_le.mp fl
  obtain ⟨es,ss⟩ := openAt w n hs sl.2 sl.1 fs fa
  obtain ⟨et,st⟩ := openAt w n ht sr.2 sl.1 (Nat.max_le.mp fr).2 fa
  apply DefEq.symm_sound
  apply DefEq.forallE_sound (DefEq.symm_sound (dom w sl.1 sr.1))
  rw [← et, ← es]
  exact DefEq.symm_sound (body (w.bind d) ss st)

theorem lamEq {u v : Expr} (dom : Related m n φ a a')
    (fl : (Expr.lam a s₁).fvb ≤ d) (fr : (Expr.lam a' t).fvb ≤ d)
    (hs : Inst s₁ [.fvar d a] 0 s') (ht : Inst t [.fvar d a] 0 t')
    (body : Related m n φ s' t') (hu : s' ≠ t' → Check s s' u) (hv : s' ≠ t' → Check s t' v)
    (left : s' ≠ t' → Typed m s n φ .full s' u) (right : s' ≠ t' → Typed m s n φ .full t' v)
    (types : s' ≠ t' → Related m n φ u v) : Related m n φ (.lam a s₁) (.lam a' t) := by
  intro w sl sr
  obtain ⟨fa,fs⟩ := Nat.max_le.mp fl
  obtain ⟨es,ss⟩ := openAt w n hs sl.2 sl.1 fs fa
  obtain ⟨et,st⟩ := openAt w n ht sr.2 sl.1 (Nat.max_le.mp fr).2 fa
  have hd := DefEq.symm_sound (dom w sl.1 sr.1)
  apply DefEq.symm_sound
  apply DefEq.lams_sound
  by_cases eq : s' = t'
  · apply DefEqLams.outer_sound hd
    rw [← es, ← et, eq]
    exact DefEqLams.refl_sound
  · apply DefEqLams.inner_sound hd
    · rw [← es, ← et]; exact DefEq.symm_sound (body (w.bind d) ss st)
    · rw [← et]; exact (right eq (w.bind d) st).1
    · rw [← es]; exact (left eq (w.bind d) ss).1
    · exact DefEq.symm_sound (types eq (w.bind d) (checkScope (hu eq) _ ss) (checkScope (hv eq) _ st))

theorem etaEq {f ty b u v : Expr} (ag : EnvironmentAgreement s n env)
    (nf : Normal s f 2) (nl : f.isLam = false) (cl : f.lbr = 0)
    (fi : Infer s f ty) (typeF : Typed m s n φ .io f ty) (rp : ty = .pi a' b ∨ Red s ty (.pi a' b))
    (domains : Related m n φ a a') (fl : (Expr.lam a s₁).fvb ≤ d) (fr : f.fvb ≤ d)
    (hs : Inst s₁ [.fvar d a] 0 s') (bodies : Related m n φ s' (.app f (.fvar d a)))
    (hu : Check s s' u) (tc : Typed m s n φ .full s' u) (hv : Inst b [.fvar d a] 0 v)
    (eq : Related m n φ u v) : Related m n φ (.lam a s₁) f := by
  intro w sl sf
  obtain ⟨fa,fs⟩ := Nat.max_le.mp fl
  have ps {P : Nat → Prop} (sc : Scoped P f) : Scoped P (.pi a' b) :=
    reduceScope rp (inferScope fi _ sc)
  obtain ⟨es,ss⟩ := openAt w n hs sl.2 sl.1 fs fa
  obtain ⟨ev,sv⟩ := openAt w n hv (ps sf).2 sl.1 (fvbBound b (ps (scopedBound f sf fr)).2) fa
  apply DefEq.eta_sound (neutralNormal n w.index nf nl cl) (typeF w sf).1 (redOr ag w rp)
    (DefEq.symm_sound (domains w sl.1 (ps sf).1))
  · have hb := bodies (w.bind d) ss ⟨scopedBind w f sf fr, Or.inr rfl, fa, scopedBind w a sl.1 fa⟩
    rw [es] at hb
    simpa only [term, World.bind, termExtend f sf fr, termExtend a sl.1 fa, extend, ite_true] using hb
  · rw [← es]; exact (tc (w.bind d) ss).1
  · rw [← ev]; exact eq (w.bind d) (checkScope hu _ ss) sv

end VLean.CoreSoundness
