/-
Examples for core rule cases that are not exercised by the semantic witnesses.
They use the term rules mirrored from PR #62 by inspection at e26f0ca3. Comparator
checks each derivation and the negative claims about substitution bounds, sort
reduction, and the natural-literal bound.
-/
import Spec.CoreExamples.StandaloneExamples
import Spec.CoreExamples.QuotientExamples
import Spec.Rules.RecursiveRecursor

import Spec.CoreExamples.NaturalExamples
import Spec.CoreExamples.Examples
import Spec.CoreExamples.StringExamples

set_option autoImplicit false

namespace VLean.Core.Examples

theorem noOutOfBounds (out : Expr) :
    ¬ Inst (.bvar 1) [propSort] 0 out := by sorry

theorem noSortReduction (out : Expr) :
    ¬ Core.Red env rowDeclarations propSort out := by sorry

theorem abstractUnderLambda :
    let x := Expr.fvar 0 propSort
    Abs (.lam propSort x) [x] 0 0 (.lam propSort (.bvar 1)) := by sorry

theorem checkLet :
    Core.Check env rowDeclarations (.letE typeSort propSort (.bvar 0)) typeSort := by sorry

theorem instantiateProjection : Inst (.proj 2 3 (.bvar 0)) [propSort] 0 (.proj 2 3 propSort) := by sorry

theorem compareFreeProjection :
    Core.DefEq env rowDeclarations (.proj 2 3 (.fvar 0 propSort)) (.proj 2 3 (.fvar 0 propSort)) true := by sorry

theorem cheapProjection : Core.Normal natEnv rowDeclarations (.proj 2 3 (.const 7 [])) 1 := by sorry

theorem partialRecursor : Core.Normal recEnv rowDeclarations (.const 8 []) 2 := by sorry

theorem partialAppliedRecursor : Core.Normal recEnv rowDeclarations (.app (.const 8 []) propSort) 1 := by sorry

theorem partialQuotientInd : Core.Normal quotEnv rowDeclarations (.const 0 [.zero]) 1 := by sorry

theorem rejectOversizeLiteral (source : Environment) (n : Nat) (ty : Expr)
    (oversize : 64 * 16777216 ≤ n.log2) : ¬ Core.Check source rowDeclarations (.natLit n) ty := by sorry

theorem compareUnfoldedPrimitive : Core.DefEq fallbackEnv rowDeclarations (.const 3 []) fallbackBody false := by sorry

theorem unfoldRightOperand :
    Core.Red fallbackEnv rowDeclarations (Primitive.app₂ 3 (.natLit 1) (.fvar 0 (.const 0 [])))
      (.app (.app fallbackBody (.natLit 1)) (.fvar 0 (.const 0 []))) := by sorry

theorem compareReducedPrimitive :
    Core.DefEq natConstructorEnv rowDeclarations (.natLit 2) (.app (.const 2 []) (.natLit 1)) true := by sorry

theorem constantLevels :
    Core.DefEq env rowDeclarations (.const 1 [.imax .zero .zero]) (.const 1 [.zero]) true := by sorry

theorem dependentLambda :
    let f := Expr.fvar 0 (.pi propSort (.bvar 0))
    let body := Expr.app f (.bvar 0)
    Core.Check env rowDeclarations (.lam propSort body) (.pi propSort (.bvar 0)) ∧
      Core.Infer env rowDeclarations (.lam propSort body) (.pi propSort (.bvar 0)) := by sorry

theorem equivalentProducts :
    Core.DefEq env rowDeclarations (.pi (.sort (.imax .zero .zero)) (.bvar 0)) (.pi propSort (.bvar 0)) true := by sorry

theorem multiplyLiterals : Core.Red arithmeticEnv rowDeclarations (Primitive.app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) := by sorry

theorem powerWithinCap : Core.Red arithmeticEnv rowDeclarations (Primitive.app₂ 9 (.natLit 2) (.natLit 2)) (.natLit 4) := by sorry


theorem etaFunction :
    let f := Expr.fvar 0 (.pi propSort propSort)
    Core.DefEq env rowDeclarations (.lam (.const 0 []) (.app f (.bvar 0))) f true := by sorry

theorem proofIrrelevance :
    let p := Expr.fvar 0 propSort
    let q := Expr.letE propSort p (.bvar 0)
    Core.DefEq env rowDeclarations (.fvar 1 p) (.fvar 2 q) true := by sorry

theorem compareUnitVariables : Core.DefEq rowEnv { rowDeclarations with toDeclarations := unitDeclarations }
    (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true ∧
    Recursive.UsesStructure rowEnv { rowDeclarations with toDeclarations := unitDeclarations }
      .unit (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true := by sorry

end VLean.Core.Examples
