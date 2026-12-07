import Spec.TermAdmission.PublicAxioms
import ConLeche.SetTheory.Derive.Univ

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission
open ConLeche.SetTheory ConLeche.SetModel

theorem standardAxiomsOnly_hypothesis (V : Type _) [ConLeche.SetTheory V]
    {history : List Declaration} (all : StandardAxiomsOnly history) :
    AxiomHypothesis V history := by
  classical
  suffices go : ∀ rest past : List Declaration, history = rest.reverse ++ past →
      SequentialAxioms V rest past [] by
    exact go history.reverse [] (by simp)
  intro rest
  induction rest with
  | nil => intro past eq; trivial
  | cons d rest ih =>
    intro past eq
    have next : history = rest.reverse ++ d :: past := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using eq
    cases d with
    | point p =>
      have off : ¬ (p.value = .axiomDecl ∧ ¬ StandardAxiom past p) :=
        fun h => h.2 (all rest.reverse p past next h.1)
      simpa only [SequentialAxioms, ite_eq_right off] using ih (.point p :: past) next
    | quotient q => exact ih (.quotient q :: past) next
    | family b => exact ih (.family b :: past) next
    | nested p => exact ih (.nested p :: past) next

theorem noUniversalRecord (V : Type _) [ConLeche.SetTheory V]
    {model : ConLeche.Name → List Nat → V} {records : ConLeche.ConstantInfo → Prop}
    (valid : ConLeche.IsModel V model records) {c : ConLeche.ConstantInfo}
    (mem : records c) (type : c.type = .forallE (.sort .zero) (.bvar 0)) : False := by
  let vs := List.replicate c.toConstantVal.levelParams.length 0
  have hit := (valid c mem vs (List.length_replicate)).1
  rw [show c.toConstantVal.type = .forallE (.sort .zero) (.bvar 0) from type] at hit
  change model c.name vs ∈ˢ piV (univ 0) (fun x : V => x) at hit
  exact not_mem_empty _ (app_mem_piV hit (empty_mem_univ 0))

end VLean.TermAdmission
