import Proof.TermAdmission.PublicAxiomCorollaries

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission
open ConLeche.SetTheory ConLeche.SetModel

theorem StandardAxiom.name {prior : List Declaration} {p : Point}
    (h : StandardAxiom prior p) :
    p.name = ConLeche.propextName ∨ p.name = ConLeche.choiceName ∨ p.name = ConLeche.quotSoundName := by
  obtain ⟨_, h | h | h⟩ := h
  · exact .inl (congrArg ConLeche.ConstantVal.name h.1.2)
  · exact .inr (.inl (congrArg ConLeche.ConstantVal.name h.1.2))
  · exact .inr (.inr h.1)

theorem noAxioms_hypothesis (V : Type _) [ConLeche.SetTheory V]
    {history : List Declaration}
    (ordinary : ∀ p, Declaration.point p ∈ history → p.value ≠ .axiomDecl) :
    AxiomHypothesis V history := by
  apply standardAxiomsOnly_hypothesis
  rintro later p past rfl kind
  exact (ordinary p (List.mem_append_right _ (.head _)) kind).elim

theorem dependentAxiomChoices (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    AxiomHypothesis V [.point h,.point P] := by
  let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
  let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
  have pOther : ¬ StandardAxiom [] P := fun st =>
    (of_decide_eq_false (by decide : decide (P.name = ConLeche.propextName ∨
      P.name = ConLeche.choiceName ∨ P.name = ConLeche.quotSoundName) = false)) st.name
  have hOther : ¬ StandardAxiom [.point P] h := fun st =>
    (of_decide_eq_false (by decide : decide (h.name = ConLeche.propextName ∨
      h.name = ConLeche.choiceName ∨ h.name = ConLeche.quotSoundName) = false)) st.name
  change SequentialAxioms V [.point P,.point h] [] []
  rw [SequentialAxioms, ite_eq_left (show P.value = .axiomDecl ∧ ¬ StandardAxiom [] P from ⟨rfl,pOther⟩)]
  dsimp only
  intro _ _ _
  refine ⟨fun _ => unitSet, (fun _ _ => unitSet_mem_univ 0), ?_⟩
  rw [SequentialAxioms, ite_eq_left (show h.value = .axiomDecl ∧ ¬ StandardAxiom [.point P] h from ⟨rfl,hOther⟩)]
  dsimp only
  intro model _ agrees
  refine ⟨fun _ => pt, ?_, trivial⟩
  intro vs len
  have hv : vs = [] := List.length_eq_zero_iff.mp len
  subst vs
  let c := inputValue (inputNames []) P.name P.universes P.type
  have value : model P.name [] = unitSet :=
    agrees (c,fun _ => unitSet) (.head _) [] rfl
  change (pt : V) ∈ˢ model P.name []
  rw [value]
  exact pt_mem_unitSet

theorem noUniversalAxiomChoice (V : Type _) [ConLeche.SetTheory V] :
    let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
    ¬ AxiomHypothesis V [.point bad] := by
  let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
  have other : ¬ StandardAxiom [] bad := fun st =>
    (of_decide_eq_false (by decide : decide (bad.name = ConLeche.propextName ∨
      bad.name = ConLeche.choiceName ∨ bad.name = ConLeche.quotSoundName) = false)) st.name
  change ¬ SequentialAxioms V [.point bad] [] []
  rw [SequentialAxioms, ite_eq_left (show bad.value = .axiomDecl ∧ ¬ StandardAxiom [] bad from ⟨rfl,other⟩)]
  intro choices
  obtain ⟨v,inhabits,_⟩ := choices (fun _ _ => empty) (by intro c h; cases h) (by intro c h; cases h)
  have member : v [] ∈ˢ piV (univ 0) (fun x : V => x) := inhabits [] rfl
  exact not_mem_empty _ (app_mem_piV member (empty_mem_univ 0))

end VLean.TermAdmission
