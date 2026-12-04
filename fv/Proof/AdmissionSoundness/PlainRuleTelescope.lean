import Proof.AdmissionSoundness.PlainRuleInputs
import Proof.AdmissionSoundness.MajorPrefix

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name ConstantVal RecRule Level)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env}
variable (m : EnvModel V E) (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
variable (cv : ConstantVal) (grade : (Name → Nat) → Nat)

private abbrev rp := D.nP + 1 + D.nctors 0
private noncomputable abbrev fam (ψ : Name → Nat) := plainRecursorFamily m D recorded member ψ cv.type (grade ψ)

theorem plainRuleTelescope (extended : EnvExtS E F) {M : Name → List Nat → V} (agree : AgreeOn E m.M M)
    (own : LfpOwn E D) (resolved : cv.type.constsResolve E = true)
    (levels : cv.type.allLevelParamsDefined cv.levelParams = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ cv.type)
    {ds : List ConLeche.Expr} {body : ConLeche.Expr}
    (major : cv.type.stripPis (rp D) = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (D.member 0) (D.lps.map .param))
        ((List.range D.nP).map (fun i => .bvar (rp D - 1 - i)))) body))
    (φ : Name → Nat) {rl : RecRule} {j : Nat} (ordinal : j < D.nctors 0)
    (owner : rl.ctor = D.ctorName 0 j) (fields : rl.nfields = D.nF 0 j) (plain : rl.fire = .plain)
    (unindexed : D.nIdx 0 = 0) (formals : ∀ q ∈ D.lps, q ∈ cv.levelParams) :
    GenFit1 F M φ cv (rp D) rl ∧ GenBackL M (fam m D recorded member cv grade) φ cv (rp D) (rp D) 0 := by
  let G := fam m D recorded member cv grade
  have transport (k : Nat) (us : List ConLeche.Level) (len : us.length = cv.levelParams.length) :
      teleS M φ k (cv.type.instantiateLevelParams cv.levelParams us) =
      teleS m.M (Level.assign cv.levelParams (lv φ us)) k cv.type := by
    rw [teleS_instLevels_assign len levels]
    exact (evalTele_congr_M agree k ConLeche.ρ₀ resolved).symm
  have prefixFit (ψ : Name → Nat) (xs : List V) (fit : FitsS (teleS m.M ψ (rp D) cv.type) xs) :=
    gradedMajorPrefix m recorded member (by unfold rp; omega) major ψ ConLeche.σ₀ ConLeche.ρ₀ xs (graded ψ) fit
  constructor
  · apply genFit1_of m agree extended (plainRuleConstructor m D recorded member cv grade extended ordinal owner fields)
      (recRuleLevelsS_plain plain)
      (plainRuleLevels m D recorded member cv grade extended φ ordinal owner plain (lfpOwn_lps_nodup recorded own member) formals)
      (fun _ => recorded) (fun _ => own.ctorConcl)
      (plainRuleParameters m D recorded member cv grade M φ plain).1
    intro us hu xs _ fit
    rw [transport _ _ hu] at fit
    exact (prefixFit _ _ fit).1
  · intro us len xs is x hx fit _ hi hm
    obtain rfl : is = [] := List.length_eq_zero_iff.mp (hi.length_eq.trans unindexed)
    rw [List.append_nil,transport _ _ len]
    rw [transport _ _ len] at fit
    apply ((prefixFit _ _ fit).2 x).mpr
    change x ∈ˢ appList (m.M (D.member 0) (D.lps.map (Level.assign cv.levelParams (lv φ us)))) (xs.take D.nP ++ []) at hm
    simpa only [List.append_nil] using hm

end VLean.AdmissionSoundness
