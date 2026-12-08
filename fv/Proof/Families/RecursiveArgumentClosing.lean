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

/-- Abstracting at the boundary can introduce only that one loose binder. -/
theorem abstractLocalLoose (depth index : Nat) (e : Expr) (bound : e.lbr ≤ index) :
    (abstractLocal depth index e).lbr ≤ index+1 := by
  induction e generalizing index with
  | fvar d A _ =>
    by_cases same : depth = d
    · subst d; simp [abstractLocal,Expr.lbr]
    · simp [abstractLocal,Expr.lbr,same]
  | bvar => simpa [abstractLocal,Expr.lbr] using Nat.le_trans bound (Nat.le_succ index)
  | sort | const | natLit | strLit => simp [abstractLocal,Expr.lbr]
  | app a b iha ihb =>
    exact Nat.max_le.mpr ⟨iha _ (Nat.max_le.mp bound).1,ihb _ (Nat.max_le.mp bound).2⟩
  | lam A B ihA ihB | pi A B ihA ihB =>
    have bounds := Nat.max_le.mp bound
    have after := ihB (index+1) (by omega)
    exact Nat.max_le.mpr ⟨ihA _ bounds.1,by omega⟩
  | letE A val body ihA ihV ihB =>
    obtain ⟨ba,rest⟩ := Nat.max_le.mp bound
    obtain ⟨bv,bb⟩ := Nat.max_le.mp rest
    have after := ihB (index+1) (by omega)
    exact Nat.max_le.mpr ⟨ihA _ ba,Nat.max_le.mpr ⟨ihV _ bv,by omega⟩⟩
  | proj c i a ih => exact ih _ bound

/-- The selected walked telescope has no loose bound variables when its
actual argument domains and endpoint have none. -/
theorem closeArgumentsLoose (args domains : List Expr) (terminal : Expr)
    (inputs : ∀ A ∈ domains, A.lbr = 0) (endpoint : terminal.lbr = 0) :
    (closeArguments args domains terminal).lbr = 0 := by
  induction args generalizing domains with
  | nil => exact endpoint
  | cons x args ih =>
    cases domains with
    | nil => cases x <;> exact endpoint
    | cons A domains =>
      have rest := ih domains (fun A h => inputs A (List.mem_cons_of_mem _ h))
      cases x <;> try exact rest
      case fvar depth ty =>
        have bound := abstractLocalLoose depth 0 (closeArguments args domains terminal) (Nat.le_of_eq rest)
        simp only [closeArguments,Expr.lbr,inputs A List.mem_cons_self,Nat.zero_max]
        omega

/-- Evaluate a function field by supplying values at its opened local
depths. This reading uses the actual Pi domains. -/
noncomputable def openedPiValue {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (idx : Nat → Nat) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (ρ : Nat → V) :
    (Nat → V) → List Expr → List Expr → Expr → V
  | σ, .fvar d _ :: args, A :: domains, terminal =>
      ConLeche.SetModel.piV (eval M φ σ ρ (term n idx A)) fun x =>
        openedPiValue n idx M φ ρ (setF σ (idx d) x) args domains terminal
  | σ, [], _, terminal | σ, _, [], terminal => eval M φ σ ρ (term n idx terminal)
  | σ, _ :: args, _ :: domains, terminal => openedPiValue n idx M φ ρ σ args domains terminal

/-- The walked closure and its open valuation reading coincide. This is
the closing half of the typed raw-to-walked field equation. -/
theorem closeArgumentsValue {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (idx : Nat → Nat) (injective : Function.Injective idx)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ρ : Nat → V)
    (args domains : List Expr) (terminal : Expr)
    (inputs : ∀ A ∈ domains, A.lbr = 0) (endpoint : terminal.lbr = 0) (σ : Nat → V) :
    eval M φ σ ρ (term n idx (closeArguments args domains terminal)) =
      openedPiValue n idx M φ ρ σ args domains terminal := by
  induction args generalizing domains σ with
  | nil => rfl
  | cons x args ih =>
    cases domains with
    | nil => cases x <;> rfl
    | cons A domains =>
      have restInputs := fun A h => inputs A (List.mem_cons_of_mem _ h)
      cases x <;> try exact ih domains restInputs σ
      case fvar depth ty =>
        simp only [closeArguments,term,eval_forallE,openedPiValue]
        congr 1
        funext x
        have closed := closeArgumentsLoose args domains terminal restInputs endpoint
        have update := abstractLocalValue n idx injective M φ σ depth x
          (closeArguments args domains terminal) 0 ρ (Nat.le_of_eq closed)
        rw [instE_zero] at update
        rw [update]
        exact ih domains restInputs (setF σ (idx depth) x)

end VLean.Core.Families
