import Proof.TermAdmission.CoverageTotality
import Proof.TermAdmission.StringInstallation
import Proof.TermAdmission.PublicAxiomCorollaries
import Proof.TermAdmission.ClassicalChoiceWitness
import Proof.TermAdmission.FalseWitness
import Proof.TermAdmission.AutoParamCovered
import Proof.TermAdmission.LibraryWitness
import Proof.TermAdmission.PublicAxiomWitnesses
import Proof.TermAdmission.PublicIotaWitness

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
      let parameter : Expr := .sort (.succ (.param 0))
      let listAt (i : Nat) : Expr := .app (.const 0 [.param 0]) (.bvar i)
      list.members.map (fun m => (m.former.index,m.former.name,m.former.type,m.ctors.map (·.type))) =
        [(0,.str .anonymous "UserList",.pi parameter parameter,
          [.pi parameter (listAt 0),.pi parameter (.pi (.bvar 0) (.pi (listAt 1) (listAt 2)))])] ∧
      syn.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.const 4 [],
          .pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 4 [])])] ∧
      syn.auxiliary.length = 1 ∧
      wrapper = ⟨9,ConLeche.autoParamName,1,Reserved.autoParamType 4,
        .definition (Reserved.autoParamBody 4)⟩ ∧
      canonical xs 9 = some ConLeche.autoParamName ∧
      b.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(10,.sort (.succ .zero),[.pi wrapped (.const 10 [])])] ∧
      Families.Strips (Reserved.annotations (canonical [.point wrapper,.nested syn,.family list]))
        wrapped (.const 4 []) := by
  obtain ⟨Γ,list,b,syn,wrapper,admitted,standard,rest⟩ := AutoParamCovered.nestedAutoParamHistory
  exact ⟨Γ,list,b,syn,wrapper,admitted,standard,standardAxiomsOnly_hypothesis V standard,rest⟩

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

theorem dependentAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      AxiomHypothesis V run.declarations := by
  obtain ⟨Γ,run,eq,_,ax⟩ := dependentAxiomHistory V
  exact ⟨Γ,run,eq,ax⟩

theorem falseWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (thm dfn : Point),
      h.declarations = [.point dfn,.point thm,.family b] ∧ b.members = [m] ∧
      m.former.name = ConLeche.falseName ∧ m.former.type = .sort .zero ∧ m.ctors = [] ∧
      thm.value = .theoremDecl (.lam (.const m.former.index []) (.bvar 0)) ∧
      thm.type = .pi (.const m.former.index []) (.const m.former.index []) ∧
      dfn.value = .definition (.sort .zero) ∧ dfn.type = .sort (.succ .zero) ∧
      StandardAxiomsOnly h.declarations ∧ AxiomHypothesis V h.declarations ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresFalse C ∧
      (∃ cv : ConLeche.ConstantVal, C (.thmInfo cv) ∧ cv.name = thm.name ∧
        cv.type = .forallE (.const ConLeche.falseName []) (.const ConLeche.falseName [])) ∧
      ∃ (cv : ConLeche.ConstantVal) (v : ConLeche.Expr) (hint : ConLeche.ReducibilityHint),
        C (.defnInfo cv v hint) ∧ cv.name = dfn.name ∧ cv.type = .sort (.succ .zero) ∧ v = .sort .zero := by
  obtain ⟨Γ,h,b,m,thm,dfn,decls,members,name,type,ctors,thmValue,thmType,dfnValue,dfnType,_,standard,
    declaresFalse,theoremRecord,definitionRecord,_⟩ := falseDeclarationWitness V
  exact ⟨Γ,h,b,m,thm,dfn,decls,members,name,type,ctors,thmValue,thmType,dfnValue,dfnType,standard,
    standardAxiomsOnly_hypothesis V standard,declaresFalse,theoremRecord,definitionRecord⟩

theorem recursorWitness (V : Type _) [ConLeche.SetTheory V] :
    let name : ConLeche.Name := .str .anonymous "Choice"
    let ch : ConLeche.Expr := .const name []
    let lf : ConLeche.Expr := .const (name.str "left") []
    let rt : ConLeche.Expr := .const (name.str "right") []
    let recExpr : ConLeche.Expr := .const (name.str "rec") [.succ .zero]
    let call (major : ConLeche.Expr) : ConLeche.Expr := .app (.app (.app (.app recExpr (.lam ch ch)) rt) lf) major
    ∃ (Γ : Families.Context) (h : Admitted Γ) (eqB choiceB : Families.Block),
      h.declarations = [.family choiceB,.family eqB] ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresEq C ∧
      (∃ caps, C (.indInfo ⟨name,[],.sort (.succ .zero)⟩ caps)) ∧
      C (.ctorInfo ⟨name.str "left",[],ch⟩ 0 0 name) ∧
      C (.ctorInfo ⟨name.str "right",[],ch⟩ 0 0 name) ∧
      (∃ type k rules, rules.length = 2 ∧
        C (.recInfo ⟨name.str "rec",[.num .anonymous 0],type⟩ 3 3 k rules) ∧
        ∀ i rl, rules[i]? = some rl →
          ∃ e, ConLeche.iotaEqOf ⟨name.str "rec",[.num .anonymous 0],type⟩ 3 3 i rl = some e) ∧
      (∃ model, ConLeche.IsModel V model C) ∧
      ∀ model, ConLeche.IsModel V model C →
        ∀ φ, ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf ≠
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call lf) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call rt) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf :=
  PublicIotaWitness.recursorReadWitness V

end VLean.TermAdmission
