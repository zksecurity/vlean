import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.Coverage
import Proof.CoreSoundness.RecursorConversion

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission
open ConLeche.SetTheory hiding empty
open ConLeche.SetModel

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
  obtain ⟨v,inhabits,_⟩ := choices (fun _ _ => ConLeche.SetTheory.empty) (by intro c h; cases h) (by intro c h; cases h)
  have member : v [] ∈ˢ piV (univ 0) (fun x : V => x) := inhabits [] rfl
  exact not_mem_empty _ (app_mem_piV member (empty_mem_univ 0))

private theorem admitAxiom {prior : List Declaration} {before : Families.Context}
    (prev : Admits prior before) (p : Point) (ax : p.value = .axiomDecl)
    (names : NewNames prior (.point p)) (fresh : Fresh before p.index)
    (ordinary : p.name ∉ Reserved.protectedNames) (closed : Families.Closed p.universes p.type)
    {u : Level} (formed : Families.HasSort before p.type u) :
    Admits (.point p :: prior) (publishPoint before p) := by
  apply Admits.point prev names
  exact .admit fresh (fun h => (ordinary h).elim) closed u formed
    (by intro v h; simp [ax,PointValue.body?] at h)
    (by intro proof h; simp [ax] at h)

private theorem sortCheck (Γ : Families.Context) (u : Level) :
    Core.Check Γ.1 Γ.2 (.sort u) (.sort (.succ u)) :=
  Recursive.baseFull (.check_sort _ ⟨rfl,rfl⟩)

/-- The choice for P allows a later choice at the dependent axiom h. -/
theorem dependentAxiomHistory (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      AxiomHypothesis V run.declarations := by
  let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
  let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
  let B := publishPoint empty P
  have Pname : P.name ∉ Reserved.protectedNames := by decide
  have hname : h.name ∉ Reserved.protectedNames := by decide
  have pStep : Admits [.point P] B :=
    admitAxiom .empty P rfl (by simp [NewNames]) (fun _ _ _ h => h.elim) Pname ⟨rfl,rfl,by decide⟩
      ⟨_,sortCheck empty .zero,.inl rfl⟩
  have hCheck : Core.Check B.1 B.2 h.type (.sort .zero) :=
    Recursive.baseFull (.check_const 0 0 0 [] _ _ rfl (.inr ⟨rfl,rfl,rfl⟩)
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  have last : Admits [.point h,.point P] (publishPoint B h) :=
    admitAxiom pStep h rfl (by simp [NewNames,Declaration.constants,P,h] <;> decide)
      (by rintro _ _ _ (old | ⟨same,_⟩) <;> contradiction) hname ⟨rfl,rfl,by decide⟩
      ⟨_,hCheck,.inl rfl⟩
  refine ⟨_,⟨_,last⟩,rfl,?_,?_⟩
  · intro d mem
    change d ∈ [Declaration.point h,Declaration.point P] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl
    · exact fun prot => (hname prot).elim
    · exact fun prot => (Pname prot).elim
  exact dependentAxiomChoices V

theorem impossibleAxiomHistory (V : Type _) [ConLeche.SetTheory V] :
    let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point bad] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      ¬ AxiomHypothesis V run.declarations := by
  let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
  have name : bad.name ∉ Reserved.protectedNames := by decide
  have formed : Families.HasSort empty bad.type .zero :=
    ⟨_,Recursive.baseFull (.check_pi _ _ _ _ _ 0 _ _ _ (by decide)
      (.inst_var 0 _ _ _ rfl (by decide) (by decide) (.get_last [] _ _ rfl))
      (sortCheck empty .zero) (.inl rfl)
      (Recursive.baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (.inl rfl)
      (.limax_zero_r _) ⟨rfl,rfl⟩),.inl rfl⟩
  have step : Admits [.point bad] (publishPoint empty bad) :=
    admitAxiom .empty bad rfl (by simp [NewNames]) (fun _ _ _ h => h.elim)
      name ⟨rfl,rfl,by decide⟩ formed
  refine ⟨_,⟨_,step⟩,rfl,?_,?_⟩
  · intro d mem
    obtain rfl : d = .point bad := List.mem_singleton.mp mem
    exact fun prot => (name prot).elim
  exact noUniversalAxiomChoice V

end VLean.TermAdmission
