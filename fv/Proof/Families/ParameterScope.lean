import Proof.Families.PrefixReferences
import Proof.Families.PreparedParameters

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality ConLeche.Sem ConLeche.Model

-- Forward preservation of the former's references through every optional
-- reduction and opening. A fresh annotation is a subterm of its domain.
theorem OpensWith.parameterReferences {Γ : Context} {ann : Nat → Option Nat} {raw : Bool} {K : Nat → Prop}
    (cl : Locality.Closed Γ.1 Γ.2 K) {t z : Expr} {xs ds : List Expr}
    (h : Opens ann Γ raw 0 t xs ds z) (ht : Kept K t) : ∀ x ∈ xs, Kept K x := by
  generalize eq : 0 = shared at h
  induction h with
  | nil => simp
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    subst shared
    have piKept : Kept K (.pi A B) := by
      rcases head with h | ⟨_,red⟩
      · exact h ▸ ht
      · exact (Locality.replayChecked cl (A := K) (fun _ => id) red ht).1
    have var : Kept K (.fvar d X) := (strip rfl).subexpression (Kept K)
      (fun _ _ h => h.1) (fun _ _ h => h.2) piKept.1
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact var
    · exact ih (Locality.openKept inst piKept.2 var) rfl _ rest

variable {V : Type _} [ConLeche.SetTheory V] {M N : ConLeche.Name → List Nat → V}

private theorem keptEval {K : Nat → Prop} (n : Names) (idx : Nat → Nat)
    (same : ∀ c, K c → M (n.constant c) = N (n.constant c))
    (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = N nm)
    (φ : ConLeche.Name → Nat) (σ ρ : Nat → V) (t : Expr) (h : Kept K t) :
    eval M φ σ ρ (term n idx t) = eval N φ σ ρ (term n idx t) := by
  have natVal (k : Nat) : ConLeche.natLitVal M k = ConLeche.natLitVal N k := by
    induction k with
    | zero => simp [ConLeche.natLitVal,literals ConLeche.natZeroName (by decide)]
    | succ k ih => simp [ConLeche.natLitVal,ih,literals ConLeche.natSuccName (by decide)]
  induction t generalizing ρ with
  | bvar | fvar | sort => rfl
  | const c us => simp only [term,eval_const,same c h]
  | app f a ihf iha => simp only [term,eval_app,ihf _ h.1,iha _ h.2]
  | lam a b iha ihb => simp only [term,eval_lam,iha _ h.1,ihb _ h.2]
  | pi a b iha ihb => simp only [term,eval_forallE,iha _ h.1,ihb _ h.2]
  | letE t v b _ ihv ihb => simp only [term,eval_letE,ihv _ h.2.1,ihb _ h.2.2]
  | proj c i t ih => simp only [term,eval_proj,ih _ h]
  | natLit k => exact natVal k
  | strLit s =>
    simp only [term,eval_strLit,ConLeche.strLitVal,natVal,
      literals ConLeche.stringOfListName (by decide), literals ConLeche.listNilName (by decide),
      literals ConLeche.charName (by decide),literals ConLeche.listConsName (by decide),
      literals ConLeche.charOfNatName (by decide)]

theorem parameterTele_agree {K : Nat → Prop} (n : Names) (xs : List Expr)
    (refs : ∀ x ∈ xs, Kept K x) (same : ∀ c, K c → M (n.constant c) = N (n.constant c))
    (literals : ∀ nm ∈ ConLeche.litGuardNames, M nm = N nm)
    (φ : ConLeche.Name → Nat) (w : World) (σ : Nat → V) :
    parameterTele M φ n w σ xs = parameterTele N φ n w σ xs := by
  induction xs generalizing w σ with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun z hz => refs z (List.mem_cons_of_mem _ hz))
    cases x <;> simp only [parameterTele,tail]
    case fvar d X => rw [keptEval n w.index same literals φ σ ConLeche.ρ₀ X (refs (.fvar d X) List.mem_cons_self)]

end VLean.Core.Families
