/-
The examples include reflexive lambda comparison and terminal non-strict beta reduction.
Usability smoke tests for the closed rules on concrete payloads and available declarations.
These examples make no circuit soundness claim. The binder example states the two expected openings with a left-domain
fresh variable alongside the equality. Its domain comparison unfolds a definition and
its opened bodies differ by zeta. Eta compares convertible domains, and proof
irrelevance compares types related by zeta. The constant examples exercise both typing
grades, parameter substitution and strict and non-strict equality. check-app consumes
a strict delta equality for an argument with a convertible type. The two negative statements test substitution bounds
and the absence of a reduction starting at a sort.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c: crates/vlean-circuit/src/rule.rs
Rule::{typing,reduction,equality,expr_substitution,ranked}, rule/order.rs Rule::level_normal and rule/natural.rs natural_constructor and natural_reduction.
The link to Rust is by inspection only. Assumptions and omitted catalog rows are in the
Spec.Rules headers. The examples include two-limb Nat typing, Unicode string expansion,
substitution through a projection, cheap projection normalization, eta fields, partially
applied recursors and an untyped Quot.ind reduction. Each example environment supplies
its external declaration facts. fv/verify.sh runs the sandboxed comparator; .github/workflows/ci.yml invokes it.
Natural examples exercise carry addition, multiplication, bounded power, comparison,
both primitive delta reductions, delta equality, successor-stuck evidence, and both
equality evidence variants. Oversize literals cannot be checked in any source environment.
Separate examples exercise the projection, structure and iota transcriptions with local
declaration facts, independently of semantic correctness.
-/
import Spec.CoreExamples.StandaloneExamples
import Spec.CoreExamples.QuotientExamples
import Spec.Rules.StructureRows

import Spec.CoreExamples.NaturalExamples
import Spec.CoreExamples.Examples
import Spec.CoreExamples.StringExamples

set_option autoImplicit false

namespace VLean.Core.Examples

theorem betaIdentity :
    Red env (.app identity propSort) propSort := by
  sorry

theorem deltaProp :
    Red env (.const 0 []) propSort := by
  sorry

theorem checkIdentity :
    Check env identity identityType := by
  sorry

theorem inferIdentityApp :
    Infer env (.app identity propSort) typeSort := by
  sorry

theorem deltaEquality :
    DefEq env (.const 0 []) propSort true := by
  sorry

theorem etaFunction :
    let f := Expr.fvar 0 (.pi propSort propSort)
    DefEq env (.lam (.const 0 []) (.app f (.bvar 0))) f true := by
  sorry

theorem binderEquality :
    let a := Expr.const 0 []
    let leftBody := Expr.letE a (.bvar 0) (.bvar 0)
    let z := Expr.fvar 0 a
    Inst leftBody [z] 0 (.letE a z (.bvar 0)) ∧
      Inst (.bvar 0) [z] 0 z ∧
      DefEq env (.lam a leftBody) (.lam propSort (.bvar 0)) true := by
  sorry

theorem proofIrrelevance :
    let p := Expr.fvar 0 propSort
    let q := Expr.letE propSort p (.bvar 0)
    DefEq env (.fvar 1 p) (.fvar 2 q) true := by
  sorry

theorem normalizeIMax :
    LNorm (.imax .zero .zero) .zero := by
  sorry

theorem constantLevels :
    DefEq env (.const 1 [.imax .zero .zero]) (.const 1 [.zero]) true := by
  sorry

theorem noOutOfBounds (out : Expr) :
    ¬ Inst (.bvar 1) [propSort] 0 out := by
  sorry

theorem noSortReduction (out : Expr) :
    ¬ Red env propSort out := by
  sorry

theorem inferUniverseArgument :
    Infer env (.const 1 [.zero]) propSort := by
  sorry

theorem checkConvertibleArgument :
    Check env (.app (.fvar 0 (.pi propSort propSort)) (.fvar 1 (.const 0 []))) propSort := by
  sorry

theorem nonStrictDefinitionEquality :
    DefEq env (.const 0 []) (.const 0 []) false := by
  sorry

theorem checkConstantTypes :
    Check env (.const 0 []) typeSort ∧ Check env (.const 1 [.zero]) propSort := by
  sorry

theorem dependentLambda :
    let f := Expr.fvar 0 (.pi propSort (.bvar 0))
    let body := Expr.app f (.bvar 0)
    Check env (.lam propSort body) (.pi propSort (.bvar 0)) ∧
      Infer env (.lam propSort body) (.pi propSort (.bvar 0)) := by
  sorry

theorem abstractUnderLambda :
    let x := Expr.fvar 0 propSort
    Abs (.lam propSort x) [x] 0 0 (.lam propSort (.bvar 1)) := by
  sorry

theorem instantiateUnderLambda :
    Inst (.lam propSort (.bvar 1)) [typeSort] 0 (.lam propSort typeSort) := by
  sorry

theorem checkProduct :
    Check env (.pi propSort propSort) typeSort := by
  sorry

theorem checkLet :
    Check env (.letE typeSort propSort (.bvar 0)) typeSort := by
  sorry

theorem equivalentSorts :
    DefEq env (.sort (.imax .zero .zero)) propSort true := by
  sorry

theorem equivalentProducts :
    DefEq env (.pi (.sort (.imax .zero .zero)) (.bvar 0)) (.pi propSort (.bvar 0)) true := by
  sorry

theorem reflexiveLambda : DefEq env identity identity true := by
  sorry

theorem terminalBeta : DefEq env (.app identity propSort) propSort false := by
  sorry

theorem checkTwoLimbNatural : Check natEnv (.natLit 16777216) (.const 0 []) := by sorry

theorem inferZeroLiteral : Infer natEnv (.natLit 0) (.const 0 []) := by sorry

theorem checkUnicodeString : Check stringEnv (.strLit "λ") (.const 0 []) := by sorry

theorem inferUnicodeString : Infer stringEnv (.strLit "λ") (.const 0 []) := by sorry

theorem compareUnicodeString : DefEq stringEnv (.strLit "λ")
    (.app (.const 1 []) (charCons 'λ' charNil)) true := by sorry

theorem instantiateProjection : Inst (.proj 2 3 (.bvar 0)) [propSort] 0 (.proj 2 3 propSort) := by
  sorry

theorem compareFreeProjection :
    DefEq env (.proj 2 3 (.fvar 0 propSort)) (.proj 2 3 (.fvar 0 propSort)) true := by
  sorry

theorem cheapProjection : Normal natEnv (.proj 2 3 (.const 7 [])) 1 := by
  sorry

theorem oneEtaField : StructureRows.EtaFields (DefEq env) 3 (.fvar 0 propSort) true
    [.proj 3 0 (.fvar 0 propSort)] := by
  sorry

theorem universeEtaData : StructureRows.EtaData (Infer env) (Red env) propSort := by
  sorry

theorem partialRecursor : Normal recEnv (.const 8 []) 2 := by
  sorry

theorem partialAppliedRecursor : Normal recEnv (.app (.const 8 []) propSort) 1 := by
  sorry

theorem reduceQuotientInd : QuotientRows.Reduction quotEnv (Red quotEnv) (DefEq quotEnv) .ind
    quotIndCall (.app identity typeSort) := by
  sorry

theorem partialQuotientInd : Normal quotEnv (.const 0 [.zero]) 1 := by
  sorry

theorem reduceSuccessorLiteral : Red natConstructorEnv (.app (.const 2 []) (.natLit 1)) (.natLit 2) :=
  by sorry

theorem addWithCarry :
    Red primitiveEnv (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) :=
  by sorry

theorem compareUnequalNaturals :
    Red primitiveEnv (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) :=
  by sorry

theorem multiplyLiterals : Red arithmeticEnv (Primitive.app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) :=
  by sorry

theorem levelSignsAndParameters : Zero (.imax (.param 0) .zero) ∧ Pos (.succ .zero) ∧
    LevelParams [.param 2] 2 :=
  by sorry

theorem powerWithinCap : Red arithmeticEnv (Primitive.app₂ 9 (.natLit 2) (.natLit 2)) (.natLit 4) :=
  by sorry

theorem unfoldStuckAddition :
    Red fallbackEnv (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
      (.app (.app fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) :=
  by sorry

theorem stuckSuccessorEvidence :
    NatSafe natConstructorEnv (.app (.const 2 []) (.fvar 0 (.const 0 []))) (.fvar 0 (.const 0 [])) ∧
    Normal natConstructorEnv (.app (.const 2 []) (.fvar 0 (.const 0 []))) 2 :=
  by sorry

theorem comparePrimitiveApplications :
    DefEq primitiveEnv (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1))
      (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) true :=
  by sorry

theorem projectFirstField :
    ProjectionRows.Reduction rowDeclarations.toDeclarations (Red rowEnv) (StringExpansion rowEnv)
      (.proj 10 0 (.app (.const 9 []) propSort)) propSort :=
  by sorry

theorem fireSingleRecursorItem :
    RecursorRows.Reduction rowEnv rowDeclarations rowBuses
      (.app (.app (.const 8 []) typeSort) (.app (.const 9 []) propSort))
      (.app (.app identity typeSort) propSort) :=
  by sorry

theorem rejectOversizeLiteral (source : Environment) (n : Nat) (ty : Expr)
    (oversize : 64 * 16777216 ≤ n.log2) : ¬ Check source (.natLit n) ty :=
  by sorry

theorem compareUnfoldedPrimitive : DefEq fallbackEnv (.const 3 []) fallbackBody false :=
  by sorry

theorem unfoldRightOperand :
    Red fallbackEnv (Primitive.app₂ 3 (.natLit 1) (.fvar 0 (.const 0 [])))
      (.app (.app fallbackBody (.natLit 1)) (.fvar 0 (.const 0 []))) :=
  by sorry

theorem compareReducedPrimitive :
    DefEq natConstructorEnv (.natLit 2) (.app (.const 2 []) (.natLit 1)) true :=
  by sorry

theorem compareUnitVariables :
    StructureRows.Equality rowEnv unitDeclarations (DefEq rowEnv) (Infer rowEnv) (Red rowEnv) (Normal rowEnv)
      (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true :=
  by sorry

end VLean.Core.Examples
