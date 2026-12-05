import Proof.Families.RecursiveHoleReading
import Proof.Families.Former

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

/-- Prefix agreement and the default values at missing names give total
agreement away from the newly installed former. -/
theorem agreeOutsideFormer {E : ConLeche.Env} {ci : ConLeche.ConstantInfo}
    {M M' : ConLeche.Name → List Nat → V} (agree : AgreeOn E M M')
    (before : OffBase E M) (after : OffBase (E.consC ci) M')
    (name : ConLeche.Name) (different : ci.name ≠ name) : M name = M' name := by
  cases hit : E.find? name with
  | none => exact (before name hit).trans (after name ((find?_consC_ne different).trans hit)).symm
  | some _ => exact agree name (by rw [hit]; rfl)

/-- The selected walked terms may have fewer references than their raw
field types. Total agreement away from the family transfers their value
without requiring a second reference-resolution theorem for reducts. -/
theorem evalClearTotal {M M' : ConLeche.Name → List Nat → V} (names : List ConLeche.Name)
    (agree : ∀ c, names.contains c = false → M c = M' c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = M' c)
    (φ : ConLeche.Name → Nat) (σ : Nat → V) (e : ConLeche.Expr)
    (clear : e.nestOcc names 0 0 = false) (ρ : Nat → V) :
    eval M φ σ ρ e = eval M' φ σ ρ e := by
  induction e generalizing ρ with
  | bvar | fvar | sort => rfl
  | const c us => exact congrFun (agree c clear) _
  | lit value =>
    have zero := literals ConLeche.natZeroName (by decide)
    have succ := literals ConLeche.natSuccName (by decide)
    have natural : ∀ k, natLitVal M k = natLitVal M' k := by
      intro k
      induction k with
      | zero => simp [natLitVal,zero]
      | succ k ih => simp [natLitVal,succ,ih]
    cases value with
    | natVal k => exact natural k
    | strVal str =>
      have ofList := literals ConLeche.stringOfListName (by decide)
      have nil := literals ConLeche.listNilName (by decide)
      have cons := literals ConLeche.listConsName (by decide)
      have char := literals ConLeche.charName (by decide)
      have ofNat := literals ConLeche.charOfNatName (by decide)
      simp only [eval_strLit,strLitVal,natural,ofList,nil,cons,char,ofNat]
  | app f a ihf iha =>
    obtain ⟨cf,ca⟩ := Bool.or_eq_false_iff.mp clear
    simp only [eval_app,ihf cf ρ,iha ca ρ]
  | lam A B ihA ihB =>
    obtain ⟨ca,cb⟩ := Bool.or_eq_false_iff.mp clear
    simp only [eval_lam,ihA ca ρ]
    congr 1
    funext x
    exact ihB cb _
  | forallE A B ihA ihB =>
    obtain ⟨ca,cb⟩ := Bool.or_eq_false_iff.mp clear
    simp only [eval_forallE,ihA ca ρ]
    congr 1
    funext x
    exact ihB cb _
  | letE A val body _ ihV ihB =>
    obtain ⟨initial,bodyClear⟩ := Bool.or_eq_false_iff.mp clear
    obtain ⟨_,valClear⟩ := Bool.or_eq_false_iff.mp initial
    simp only [eval_letE,ihV valClear ρ]
    exact ihB bodyClear _
  | proj c i a ih => simp only [eval_proj,ih clear ρ]

theorem evalTeleClearTotal {M M' : ConLeche.Name → List Nat → V} (names : List ConLeche.Name)
    (agree : ∀ c, names.contains c = false → M c = M' c)
    (literals : ∀ c ∈ ConLeche.litGuardNames, M c = M' c)
    (φ : ConLeche.Name → Nat) (σ : Nat → V) :
    ∀ count e, e.nestOcc names 0 0 = false → ∀ ρ,
      evalTele M φ σ count ρ e = evalTele M' φ σ count ρ e := by
  intro count
  induction count with
  | zero => exact fun _ _ _ => rfl
  | succ count ih =>
    intro e clear ρ
    cases e
    case forallE A B =>
      obtain ⟨ca,cb⟩ := Bool.or_eq_false_iff.mp clear
      simp only [evalTele,evalClearTotal names agree literals φ σ A ca ρ]
      congr 1
      funext x
      exact ih B cb (ConLeche.push x ρ)
    all_goals
      simp only [evalTele]
      congr 1
      funext x
      exact ih (.bvar 0) rfl ρ

end VLean.Core.Families
