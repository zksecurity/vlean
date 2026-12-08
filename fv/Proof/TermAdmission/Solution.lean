import Proof.TermAdmission.CoverageTotality
import Proof.TermAdmission.StringInstallation
import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.ClassicalChoiceWitness
import Proof.TermAdmission.FalseWitness
import Proof.TermAdmission.AutoParamCovered
import Proof.TermAdmission.LibraryWitness

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (ax : AxiomHypothesis V h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  StringCertificate.soundnessWithCheckedPrelude V Γ h (admits_stringCovered h.reaches) ax accepted

theorem soundnessStandard (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (standard : StandardAxiomsOnly h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) :=
  soundness V Γ h (standardAxiomsOnly_hypothesis V standard) accepted

theorem noFalseType (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (standard : StandardAxiomsOnly h.declarations) (accepted : StringCertificate.Accepted)
    (hasFalse : ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate h.declarations)))
    {c : ConLeche.ConstantInfo} (declared : c ∈ ConLeche.constantsOf (translate h.declarations)) :
    c.type ≠ .const ConLeche.falseName [] := by
  intro eq
  obtain ⟨_,valid⟩ := soundnessStandard V Γ h standard accepted
  apply valid.no_false_record hasFalse (t := c.name) (ps := c.toConstantVal.levelParams)
  refine ⟨c,declared,?_⟩
  rw [← eq]
  cases c <;> rfl

theorem standardAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      (∀ name ∈ [ConLeche.propextName, ConLeche.choiceName, ConLeche.quotSoundName],
        ∃ p : Point, Declaration.point p ∈ h.declarations ∧ p.name = name ∧ p.value = .axiomDecl) ∧
      ∀ k : QuotientPackage.Part, ∃ q : QuotientEntry,
        Declaration.quotient q ∈ h.declarations ∧ q.part = k := by
  obtain ⟨Γ,h,_,standard,axioms,parts,_⟩ := allStandardAxiomsWitness V
  exact ⟨Γ,h,standard,standardAxiomsOnly_hypothesis V standard,axioms,parts⟩

theorem nestedAutoParamWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (list b : Families.Block) (syn : Families.Nested.PublicBlock)
      (wrapper : Point),
      let xs : List Declaration := [.family b,.point wrapper,.nested syn,.family list]
      let wrapped : Expr := Families.apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 []]
      Admits xs Γ ∧ StandardAxiomsOnly xs ∧ AxiomHypothesis V xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) =
        [(0,.str .anonymous "UserList")] ∧
      syn.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.const 4 [],
          .pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 4 [])])] ∧
      wrapper = ⟨9,ConLeche.autoParamName,1,Reserved.autoParamType 4,
        .definition (Reserved.autoParamBody 4)⟩ ∧
      canonical xs 9 = some ConLeche.autoParamName ∧
      b.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(10,.sort (.succ .zero),[.pi wrapped (.const 10 [])])] ∧
      Families.Strips (Reserved.annotations (canonical [.point wrapper,.nested syn,.family list]))
        wrapped (.const 4 []) := by
  obtain ⟨Γ,list,b,syn,wrapper,admitted,_,standard,listMember,_,syntaxSignature,
    wrapperShape,familySignature,canonicalSlot,_,saturated,_,_⟩ :=
    AutoParamCovered.autoParamOrdinaryFamilyClosed
  exact ⟨Γ,list,b,syn,wrapper,admitted,standard,standardAxiomsOnly_hypothesis V standard,
    listMember,syntaxSignature,wrapperShape,canonicalSlot,familySignature,saturated⟩

theorem libraryWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (div ofList : Point) (s c : Families.Block)
      (sm cm : Families.Member),
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      (∀ p : Point, Declaration.point p ∈ h.declarations → p.value ≠ .axiomDecl) ∧
      Declaration.point div ∈ h.declarations ∧ div.name = ConLeche.natDivName ∧
      canonical h.declarations div.index = some ConLeche.natDivName ∧
      Declaration.family c ∈ h.declarations ∧ c.members = [cm] ∧ cm.former.name = ConLeche.charName ∧
      canonical h.declarations cm.former.index = some ConLeche.charName ∧
      Declaration.family s ∈ h.declarations ∧ s.members = [sm] ∧ sm.former.name = ConLeche.stringName ∧
      canonical h.declarations sm.former.index = some ConLeche.stringName ∧
      Declaration.point ofList ∈ h.declarations ∧ ofList.name = ConLeche.stringOfListName ∧
      canonical h.declarations ofList.index = some ConLeche.stringOfListName :=
  LibraryWitness.witness V

theorem falseWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (thm dfn : Point),
      h.declarations = [.point dfn,.point thm,.family b] ∧ b.members = [m] ∧
      m.former.name = ConLeche.falseName ∧ m.former.type = .sort .zero ∧ m.ctors = [] ∧
      thm.value = .theoremDecl (.lam (.const m.former.index []) (.bvar 0)) ∧
      thm.type = .pi (.const m.former.index []) (.const m.former.index []) ∧
      dfn.value = .definition (.sort .zero) ∧ dfn.type = .sort (.succ .zero) ∧
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate h.declarations)) := by
  obtain ⟨Γ,h,b,m,thm,dfn,decls,members,name,type,ctors,thmValue,thmType,dfnValue,dfnType,_,standard,
    declaresFalse,_⟩ := falseDeclarationWitness V
  exact ⟨Γ,h,b,m,thm,dfn,decls,members,name,type,ctors,thmValue,thmType,dfnValue,dfnType,standard,
    standardAxiomsOnly_hypothesis V standard,declaresFalse⟩

end VLean.TermAdmission
