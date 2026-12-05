import Proof.CoreSoundness.RecursiveMotive
set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.Model.Rules
variable {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env}
variable {n : Names} {φ : ConLeche.Name → Nat} {m : EnvModel V env}
variable {a a' s₁ t s' t' : Expr} {d : Nat}

theorem lamEq {u v : Expr} (dom : Related m n φ a a')
    (fl : (Expr.lam a s₁).fvb ≤ d) (fr : (Expr.lam a' t).fvb ≤ d)
    (hs : Inst s₁ [.fvar d a] 0 s') (ht : Inst t [.fvar d a] 0 t')
    (body : Related m n φ s' t') (hu : s' ≠ t' → ScopeResult s' u) (hv : s' ≠ t' → ScopeResult t' v)
    (left : s' ≠ t' → TypingValue m n φ .full s' u) (right : s' ≠ t' → TypingValue m n φ .full t' v)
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
    · exact DefEq.symm_sound (types eq (w.bind d) (hu eq _ ss) (hv eq _ st))

theorem etaEq {f ty b u v : Expr}
    (neutralF : ∀ r, (term n r f).ioNeutral = true)
    (fi : ScopeResult f ty) (typeF : TypingValue m n φ .io f ty) (rp : Reduced m n φ ty (.pi a' b))
    (domains : Related m n φ a a') (fl : (Expr.lam a s₁).fvb ≤ d) (fr : f.fvb ≤ d)
    (hs : Inst s₁ [.fvar d a] 0 s') (bodies : Related m n φ s' (.app f (.fvar d a)))
    (hu : ScopeResult s' u) (tc : TypingValue m n φ .full s' u) (hv : Inst b [.fvar d a] 0 v)
    (eq : Related m n φ u v) : Related m n φ (.lam a s₁) f := by
  intro w sl sf
  obtain ⟨fa,fs⟩ := Nat.max_le.mp fl
  have ps {P : Nat → Prop} (sc : Scoped P f) : Scoped P (.pi a' b) :=
    rp.scope _ (fi _ sc)
  obtain ⟨es,ss⟩ := openAt w n hs sl.2 sl.1 fs fa
  obtain ⟨ev,sv⟩ := openAt w n hv (ps sf).2 sl.1 (fvbBound b (ps (scopedBound f sf fr)).2) fa
  apply DefEq.eta_sound (neutralF w.index) (typeF w sf).1 (rp.value w (fi _ sf))
    (DefEq.symm_sound (domains w sl.1 (ps sf).1))
  · have hb := bodies (w.bind d) ss ⟨scopedBind w f sf fr, Or.inr rfl, fa, scopedBind w a sl.1 fa⟩
    rw [es] at hb
    simpa only [term, World.bind, termExtend f sf fr, termExtend a sl.1 fa, extend, ite_true] using hb
  · rw [← es]; exact (tc (w.bind d) ss).1
  · rw [← ev]; exact eq (w.bind d) (hu _ ss) sv

end VLean.Core.Recursive
