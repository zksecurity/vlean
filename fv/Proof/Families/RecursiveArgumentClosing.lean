import Proof.Families.RecursiveInvariance
import ConLeche.Semantics.EvalClose

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem

/-- Closing an opened local is a valuation update. The bound on loose
variables is sufficient; other free locals may have arbitrary depths. -/
theorem abstractLocalValue {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (idx : Nat → Nat) (injective : Function.Injective idx)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (σ : Nat → V) (depth : Nat) (x : V) (e : Expr) (index : Nat) (ρ : Nat → V)
    (bound : e.lbr ≤ index) :
    eval M φ σ (instE index x ρ) (term n idx (abstractLocal depth index e)) =
      eval M φ (setF σ (idx depth) x) ρ (term n idx e) := by
  induction e generalizing index ρ with
  | bvar i =>
    have below : i < index := by change i+1 ≤ index at bound; omega
    simp [abstractLocal,term,instE,below,show i ≠ index by omega]
  | fvar d A _ =>
    by_cases same : depth = d
    · subst d; simp [abstractLocal,term,instE,setF]
    · have apart : idx depth ≠ idx d := fun h => same (injective h)
      simp [abstractLocal,term,setF,same,Ne.symm apart]
  | sort | const | natLit | strLit => rfl
  | app a b iha ihb =>
    obtain ⟨ba,bb⟩ := Nat.max_le.mp bound
    simp only [abstractLocal,term,eval_app,iha index ρ ba,ihb index ρ bb]
  | lam A B ihA ihB =>
    obtain ⟨ba,bb⟩ := Nat.max_le.mp bound
    have bodyBound : B.lbr ≤ index+1 := by omega
    simp only [abstractLocal,term,eval_lam,ihA index ρ ba]
    congr 1
    funext y
    rw [push_instE]
    exact ihB (index+1) (ConLeche.push y ρ) bodyBound
  | pi A B ihA ihB =>
    obtain ⟨ba,bb⟩ := Nat.max_le.mp bound
    have bodyBound : B.lbr ≤ index+1 := by omega
    simp only [abstractLocal,term,eval_forallE,ihA index ρ ba]
    congr 1
    funext y
    rw [push_instE]
    exact ihB (index+1) (ConLeche.push y ρ) bodyBound
  | letE A val body _ ihV ihB =>
    obtain ⟨_,bb⟩ := Nat.max_le.mp bound
    obtain ⟨bv,br⟩ := Nat.max_le.mp bb
    have bodyBound : body.lbr ≤ index+1 := by omega
    simp only [abstractLocal,term,eval_letE,ihV index ρ bv]
    rw [push_instE]
    exact ihB (index+1) (ConLeche.push (eval M φ (setF σ (idx depth) x) ρ (term n idx val)) ρ) bodyBound
  | proj c i a ih =>
    simp only [abstractLocal,term,eval_proj,ih index ρ bound]

end VLean.Core.Families
