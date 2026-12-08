/- The nested arm states the planned replacement of circuit admission. Rust at
the pinned revision still implements the kernel-style private pipeline. Its
source pins trigger re-inspection of proof-side audit material; they do not
link this replacement rule to current Rust acceptance. The nested claims say
nothing about the circuit until that replacement is implemented.

Public nested admission witnesses. Rose is admitted after one unprotected
UserList family by the complete public certificate. Its original and auxiliary
recursors have the literal public types and rule bodies in Rose.lean, and the
auxiliary iota step selects the list nil minor.

The second theorem independently witnesses the certificate with the preceding
history's source groups, roles and annotation identities. No private compiler,
shadow, restoration or accepted-checker premise is an input to admission.
The name-guard theorem rejects every nested presentation claiming Nat, including
one with surplus auxiliary classes (store.rs:507–527).

The relevant Rust source interfaces are pinned in fv/nested-rule-sources.json;
verify.py checks those pins and the reserved identities against the export.
The private compile/check/restore transcription is proof-side audit material.
-/
import Spec.TermAdmission.Admitted
import Spec.NestedAdmission.Rose
import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Spec.TermAdmission.Coverage
import Spec.TermAdmission.PublicAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested
open VLean.FamilySoundness.NestedRose

theorem nestedRoseWitness :
    ∃ (Γ : Context) (list : Block),
      Admits [.nested block,.family list] Γ ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Γ.2.ctorOf 1 0 0 ∧
      Γ.2.recItem 6 0 1 5 nodeRhs ∧ Γ.2.recItem 7 0 0 1 nilRhs ∧ Γ.2.recItem 7 1 2 2 consRhs ∧
      Red Γ.1 Γ.2 auxCall nilBranch := by sorry

theorem nestedRosePublicCertificate :
    ∃ (list : Block) (before after : Context)
      (src : PublicCheck.Sources before (sourceGroups [.family list]))
      (w : PublicCheck.RelaxedWitness),
      Admits [.family list] before ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      NewNames [.family list] (.nested block) ∧
      (∀ c ∈ block.constants, c.name ∉ Reserved.protectedNames) ∧
      PublicCheck.RelaxedCertificate (Reserved.roles (canonical [.family list]))
        (Reserved.annotations (canonical [.family list])) (sourceGroups [.family list])
        before block src w after := by sorry

theorem nestedNatRejected (xs : List Declaration) (Γ : Context) (p : PublicBlock)
    (admitted : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (named : ∃ c ∈ p.constants, c.name = ConLeche.natName) : False := by sorry

theorem nestedRoseCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list : Block),
      let xs : List Declaration := [.nested block,.family list]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs)) := by sorry

theorem nestedMutualCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list : Block) (p : PublicBlock),
      let xs : List Declaration := [.nested p,.family list]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧
      p.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.pi (.app (.const 0 [.zero]) (.const 5 [])) (.const 4 [])]),
         (5,.sort (.succ .zero),[.pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 5 [])])] ∧
      p.auxiliary.length = 2 ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs)) := by sorry

theorem nestedThroughNestedCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list : Block) (box p : PublicBlock),
      let xs : List Declaration := [.nested p,.nested box,.family list]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      box.original.numUniverses = 0 ∧ box.original.numParams = 1 ∧
      box.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.pi (.sort (.succ .zero)) (.sort (.succ .zero)),
          [.pi (.sort (.succ .zero)) (.pi (.bvar 0) (.app (.const 4 []) (.bvar 1))),
           .pi (.sort (.succ .zero)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 0)))
             (.app (.const 4 []) (.bvar 1)))])] ∧
      box.auxiliary.length = 1 ∧ p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧
      p.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(9,.sort (.succ .zero),[.pi (.app (.const 4 []) (.const 9 [])) (.const 9 [])])] ∧
      p.auxiliary.length = 2 ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs)) := by sorry

theorem autoParamOrdinaryFamilyCoveredModel (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Context) (list b : Block) (syn : PublicBlock) (wrapper : Point),
      let xs : List Declaration := [.family b,.point wrapper,.nested syn,.family list]
      let ann := Reserved.annotations (canonical [.point wrapper,.nested syn,.family list])
      let wrapped : Expr := apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 []]
      let under : Expr := apps (.const 9 [.succ .zero]) [.const 4 []]
      let over : Expr := apps (.const 9 [.succ .zero]) [.const 4 [],.const 5 [],.const 5 []]
      Admits xs Γ ∧ (∀ d ∈ xs, Covered d) ∧ StandardAxiomsOnly xs ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Reserved.syntaxWitness 4 syn = true ∧
      syn.original.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(4,.sort (.succ .zero),[.const 4 [],
          .pi (.app (.const 0 [.zero]) (.const 4 [])) (.const 4 [])])] ∧
      wrapper = ⟨9,ConLeche.autoParamName,1,Reserved.autoParamType 4,
        .definition (Reserved.autoParamBody 4)⟩ ∧
      b.members.map (fun m => (m.former.index,m.former.type,m.ctors.map (·.type))) =
        [(10,.sort (.succ .zero),[.pi wrapped (.const 10 [])])] ∧
      canonical xs 9 = some ConLeche.autoParamName ∧ ann 9 = some 2 ∧
      Strips ann wrapped (.const 4 []) ∧
      (∀ out, Strips ann under out → out = under) ∧
      (∀ out, Strips ann over out → out = over) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate xs)) := by sorry

end VLean.TermAdmission
