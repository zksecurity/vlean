/-
Non-vacuity examples, no soundness claim. The following groups exhibit finite circuit-rule derivations:
* Kernel terms: beta, delta, zeta, typing at both grades, lambda/eta comparison,
  irrelevance, universe substitution, conversion and strictness.
* Structural operations: level signs and order, substitution bounds and projection traversal.
* Literals: Nat and Unicode strings, carry addition, multiplication, power, comparison,
  primitive unfolding on either operand, successor guards and both equality evidence forms.
* Recursive family rows and their premises: projection, eta fields and unit equality, partial recursors, iota and Quot.ind.
The negative examples exclude reduction from a sort, an out-of-range substitution and
typing a literal above the size cap. Each environment supplies the named declaration
facts. Spec.Rules documents each Rust mirror and the validated-store assumptions.
Inspected at commit accc4236a265b9d4078b848cd3bd99dc85f6b112.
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
    Circuit.Red env rowDeclarations (.app identity propSort) propSort := by sorry

theorem deltaProp :
    Circuit.Red env rowDeclarations (.const 0 []) propSort := by sorry

theorem checkIdentity :
    Circuit.Check env rowDeclarations identity identityType := by sorry

theorem inferIdentityApp :
    Circuit.Infer env rowDeclarations (.app identity propSort) typeSort := by sorry

theorem deltaEquality :
    Circuit.DefEq env rowDeclarations (.const 0 []) propSort true := by sorry

theorem etaFunction :
    let f := Expr.fvar 0 (.pi propSort propSort)
    Circuit.DefEq env rowDeclarations (.lam (.const 0 []) (.app f (.bvar 0))) f true := by sorry

theorem binderEquality :
    let a := Expr.const 0 []
    let leftBody := Expr.letE a (.bvar 0) (.bvar 0)
    let z := Expr.fvar 0 a
    Inst leftBody [z] 0 (.letE a z (.bvar 0)) ∧
      Inst (.bvar 0) [z] 0 z ∧
      Circuit.DefEq env rowDeclarations (.lam a leftBody) (.lam propSort (.bvar 0)) true := by sorry

theorem proofIrrelevance :
    let p := Expr.fvar 0 propSort
    let q := Expr.letE propSort p (.bvar 0)
    Circuit.DefEq env rowDeclarations (.fvar 1 p) (.fvar 2 q) true := by sorry

theorem normalizeIMax :
    LNorm (.imax .zero .zero) .zero := by sorry

theorem constantLevels :
    Circuit.DefEq env rowDeclarations (.const 1 [.imax .zero .zero]) (.const 1 [.zero]) true := by sorry

theorem noOutOfBounds (out : Expr) :
    ¬ Inst (.bvar 1) [propSort] 0 out := by sorry

theorem noSortReduction (out : Expr) :
    ¬ Circuit.Red env rowDeclarations propSort out := by sorry

theorem inferUniverseArgument :
    Circuit.Infer env rowDeclarations (.const 1 [.zero]) propSort := by sorry

theorem checkConvertibleArgument :
    Circuit.Check env rowDeclarations (.app (.fvar 0 (.pi propSort propSort)) (.fvar 1 (.const 0 []))) propSort := by sorry

theorem nonStrictDefinitionEquality :
    Circuit.DefEq env rowDeclarations (.const 0 []) (.const 0 []) false := by sorry

theorem checkConstantTypes :
    Circuit.Check env rowDeclarations (.const 0 []) typeSort ∧ Circuit.Check env rowDeclarations (.const 1 [.zero]) propSort := by sorry

theorem dependentLambda :
    let f := Expr.fvar 0 (.pi propSort (.bvar 0))
    let body := Expr.app f (.bvar 0)
    Circuit.Check env rowDeclarations (.lam propSort body) (.pi propSort (.bvar 0)) ∧
      Circuit.Infer env rowDeclarations (.lam propSort body) (.pi propSort (.bvar 0)) := by sorry

theorem abstractUnderLambda :
    let x := Expr.fvar 0 propSort
    Abs (.lam propSort x) [x] 0 0 (.lam propSort (.bvar 1)) := by sorry

theorem instantiateUnderLambda :
    Inst (.lam propSort (.bvar 1)) [typeSort] 0 (.lam propSort typeSort) := by sorry

theorem checkProduct :
    Circuit.Check env rowDeclarations (.pi propSort propSort) typeSort := by sorry

theorem checkLet :
    Circuit.Check env rowDeclarations (.letE typeSort propSort (.bvar 0)) typeSort := by sorry

theorem equivalentSorts :
    Circuit.DefEq env rowDeclarations (.sort (.imax .zero .zero)) propSort true := by sorry

theorem equivalentProducts :
    Circuit.DefEq env rowDeclarations (.pi (.sort (.imax .zero .zero)) (.bvar 0)) (.pi propSort (.bvar 0)) true := by sorry

theorem reflexiveLambda : Circuit.DefEq env rowDeclarations identity identity true := by sorry

theorem terminalBeta : Circuit.DefEq env rowDeclarations (.app identity propSort) propSort false := by sorry

theorem checkTwoLimbNatural : Circuit.Check natEnv rowDeclarations (.natLit 16777216) (.const 0 []) := by sorry

theorem inferZeroLiteral : Circuit.Infer natEnv rowDeclarations (.natLit 0) (.const 0 []) := by sorry

theorem checkUnicodeString : Circuit.Check stringEnv rowDeclarations (.strLit "λ") (.const 0 []) := by sorry

theorem inferUnicodeString : Circuit.Infer stringEnv rowDeclarations (.strLit "λ") (.const 0 []) := by sorry

theorem compareUnicodeString : Circuit.DefEq stringEnv rowDeclarations (.strLit "λ")
    (.app (.const 1 []) (charCons 'λ' charNil)) true := by sorry

theorem instantiateProjection : Inst (.proj 2 3 (.bvar 0)) [propSort] 0 (.proj 2 3 propSort) := by sorry

theorem compareFreeProjection :
    Circuit.DefEq env rowDeclarations (.proj 2 3 (.fvar 0 propSort)) (.proj 2 3 (.fvar 0 propSort)) true := by sorry

theorem cheapProjection : Circuit.Normal natEnv rowDeclarations (.proj 2 3 (.const 7 [])) 1 := by sorry

theorem oneEtaField : StructureRows.EtaFields (Circuit.DefEq env rowDeclarations) 3 (.fvar 0 propSort) true
    [.proj 3 0 (.fvar 0 propSort)] := by sorry

theorem universeEtaData : StructureRows.EtaData (Circuit.Infer env rowDeclarations) (Circuit.Red env rowDeclarations) propSort := by sorry

theorem partialRecursor : Circuit.Normal recEnv rowDeclarations (.const 8 []) 2 := by sorry

theorem partialAppliedRecursor : Circuit.Normal recEnv rowDeclarations (.app (.const 8 []) propSort) 1 := by sorry

theorem reduceQuotientInd : Circuit.Red quotEnv rowDeclarations quotIndCall (.app identity typeSort) ∧
    Recursive.Rooted (Recursive.FullRow quotEnv rowDeclarations) (fun inputs =>
      QuotientRows.Reduction quotEnv (Recursive.Red inputs) (Recursive.DefEq inputs) .ind quotIndCall (.app identity typeSort)) := by sorry

theorem partialQuotientInd : Circuit.Normal quotEnv rowDeclarations (.const 0 [.zero]) 1 := by sorry

theorem reduceSuccessorLiteral : Circuit.Red natConstructorEnv rowDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) := by sorry

theorem addWithCarry :
    Circuit.Red primitiveEnv rowDeclarations (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) := by sorry

theorem compareUnequalNaturals :
    Circuit.Red primitiveEnv rowDeclarations (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) := by sorry

theorem multiplyLiterals : Circuit.Red arithmeticEnv rowDeclarations (Primitive.app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) := by sorry

theorem levelSignsAndParameters : Zero (.imax (.param 0) .zero) ∧ Pos (.succ .zero) ∧
    LevelParams [.param 2] 2 := by sorry

theorem powerWithinCap : Circuit.Red arithmeticEnv rowDeclarations (Primitive.app₂ 9 (.natLit 2) (.natLit 2)) (.natLit 4) := by sorry

theorem unfoldStuckAddition :
    Circuit.Red fallbackEnv rowDeclarations (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
      (.app (.app fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) := by sorry

theorem stuckSuccessorEvidence :
    Circuit.NatSafe natConstructorEnv rowDeclarations (.app (.const 2 []) (.fvar 0 (.const 0 []))) (.fvar 0 (.const 0 [])) ∧
    Circuit.Normal natConstructorEnv rowDeclarations (.app (.const 2 []) (.fvar 0 (.const 0 []))) 2 := by sorry

theorem comparePrimitiveApplications :
    Circuit.DefEq primitiveEnv rowDeclarations (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1))
      (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) true := by sorry

theorem projectFirstField : Circuit.Red rowEnv rowDeclarations (.proj 10 0 (.app (.const 9 []) propSort)) propSort ∧
    Recursive.ProjectionRoot rowEnv rowDeclarations (fun _ => Recursive.transcribedFull) .field
      (.proj 10 0 (.app (.const 9 []) propSort)) propSort := by sorry

theorem fireSingleRecursorItem : Circuit.Red rowEnv rowDeclarations
    (.app (.app (.const 8 []) typeSort) (.app (.const 9 []) propSort)) (.app (.app identity typeSort) propSort) ∧
    Recursive.Rooted (Recursive.FullRow rowEnv rowDeclarations) (fun inputs =>
      RecursorRows.ReductionAt rowEnv rowDeclarations (Recursive.iotaBuses rowDeclarations inputs (fun _ _ => True)) .ordinary
        (.app (.app (.const 8 []) typeSort) (.app (.const 9 []) propSort)) (.app (.app identity typeSort) propSort)) := by sorry

theorem rejectOversizeLiteral (source : Environment) (n : Nat) (ty : Expr)
    (oversize : 64 * 16777216 ≤ n.log2) : ¬ Circuit.Check source rowDeclarations (.natLit n) ty := by sorry

theorem compareUnfoldedPrimitive : Circuit.DefEq fallbackEnv rowDeclarations (.const 3 []) fallbackBody false := by sorry

theorem unfoldRightOperand :
    Circuit.Red fallbackEnv rowDeclarations (Primitive.app₂ 3 (.natLit 1) (.fvar 0 (.const 0 [])))
      (.app (.app fallbackBody (.natLit 1)) (.fvar 0 (.const 0 []))) := by sorry

theorem compareReducedPrimitive :
    Circuit.DefEq natConstructorEnv rowDeclarations (.natLit 2) (.app (.const 2 []) (.natLit 1)) true := by sorry

theorem compareUnitVariables : Circuit.DefEq rowEnv { rowDeclarations with toDeclarations := unitDeclarations }
    (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true ∧
    Recursive.StructureRoot rowEnv { rowDeclarations with toDeclarations := unitDeclarations }
      (fun _ => Recursive.transcribedFull) .unit (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true := by sorry

end VLean.Core.Examples
