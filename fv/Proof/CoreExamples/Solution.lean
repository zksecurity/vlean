import Proof.CoreExamples.NaturalExamples
import Proof.CoreExamples.BaseExamples
import Proof.CoreSoundness.FamilyEmbedding
import Proof.CoreExamples.Inversion

set_option autoImplicit false
namespace VLean.Core.Examples
open Core.Recursive (fullLegacy)

theorem noOutOfBounds (out : Expr) :
    ¬ Inst (.bvar 1) [propSort] 0 out :=
  BaseExamples.noOutOfBounds out

theorem noSortReduction (out : Expr) :
    ¬ Core.Red env rowDeclarations propSort out :=
  fun step => Inversion.noSort step

theorem abstractUnderLambda :
    let x := Expr.fvar 0 propSort
    Abs (.lam propSort x) [x] 0 0 (.lam propSort (.bvar 1)) :=
  BaseExamples.abstractUnderLambda

theorem checkLet :
    Core.Check env rowDeclarations (.letE typeSort propSort (.bvar 0)) typeSort :=
  fullLegacy BaseExamples.checkLet

theorem instantiateProjection : Inst (.proj 2 3 (.bvar 0)) [propSort] 0 (.proj 2 3 propSort) :=
  BaseExamples.instantiateProjection

theorem compareFreeProjection :
    Core.DefEq env rowDeclarations (.proj 2 3 (.fvar 0 propSort)) (.proj 2 3 (.fvar 0 propSort)) true :=
  fullLegacy BaseExamples.compareFreeProjection

theorem cheapProjection : Core.Recursive.Normal (Core.Recursive.Full natEnv rowDeclarations) (.proj 2 3 (.const 7 [])) 1 :=
  fullLegacy BaseExamples.cheapProjection

theorem partialRecursor : Core.Recursive.Normal (Core.Recursive.Full recEnv rowDeclarations) (.const 8 []) 2 :=
  fullLegacy BaseExamples.partialRecursor

theorem partialAppliedRecursor : Core.Recursive.Normal (Core.Recursive.Full recEnv rowDeclarations) (.app (.const 8 []) propSort) 1 :=
  fullLegacy BaseExamples.partialAppliedRecursor

theorem partialQuotientInd : Core.Recursive.Normal (Core.Recursive.Full quotEnv rowDeclarations) (.const 0 [.zero]) 1 :=
  fullLegacy BaseExamples.partialQuotientInd

theorem rejectOversizeLiteral (source : Environment) (n : Nat) (ty : Expr)
    (oversize : 64 * 16777216 ≤ n.log2) : ¬ Core.Check source rowDeclarations (.natLit n) ty :=
  fun step => Inversion.literalCap oversize step

theorem compareUnfoldedPrimitive : Core.DefEq fallbackEnv rowDeclarations (.const 3 []) fallbackBody false :=
  fullLegacy BaseExamples.compareUnfoldedPrimitive

theorem unfoldRightOperand :
    Core.Red fallbackEnv rowDeclarations (Primitive.app₂ 3 (.natLit 1) (.fvar 0 (.const 0 [])))
      (.app (.app fallbackBody (.natLit 1)) (.fvar 0 (.const 0 []))) :=
  fullLegacy BaseExamples.unfoldRightOperand

theorem compareReducedPrimitive :
    Core.DefEq natConstructorEnv rowDeclarations (.natLit 2) (.app (.const 2 []) (.natLit 1)) true :=
  fullLegacy BaseExamples.compareReducedPrimitive

theorem constantLevels :
    Core.DefEq env rowDeclarations (.const 1 [.imax .zero .zero]) (.const 1 [.zero]) true :=
  fullLegacy BaseExamples.constantLevels

theorem dependentLambda :
    let f := Expr.fvar 0 (.pi propSort (.bvar 0))
    let body := Expr.app f (.bvar 0)
    Core.Check env rowDeclarations (.lam propSort body) (.pi propSort (.bvar 0)) ∧
      Core.Infer env rowDeclarations (.lam propSort body) (.pi propSort (.bvar 0)) :=
  ⟨fullLegacy BaseExamples.dependentLambda.1,fullLegacy BaseExamples.dependentLambda.2⟩

theorem equivalentProducts :
    Core.DefEq env rowDeclarations (.pi (.sort (.imax .zero .zero)) (.bvar 0)) (.pi propSort (.bvar 0)) true :=
  fullLegacy BaseExamples.equivalentProducts

theorem multiplyLiterals : Core.Red arithmeticEnv rowDeclarations (Primitive.app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) :=
  fullLegacy BaseExamples.multiplyLiterals

theorem powerWithinCap : Core.Red arithmeticEnv rowDeclarations (Primitive.app₂ 9 (.natLit 2) (.natLit 2)) (.natLit 4) :=
  fullLegacy BaseExamples.powerWithinCap


theorem etaFunction :
    let f := Expr.fvar 0 (.pi propSort propSort)
    Core.DefEq env rowDeclarations (.lam (.const 0 []) (.app f (.bvar 0))) f true :=
  fullLegacy BaseExamples.etaFunction

theorem proofIrrelevance :
    let p := Expr.fvar 0 propSort
    let q := Expr.letE propSort p (.bvar 0)
    Core.DefEq env rowDeclarations (.fvar 1 p) (.fvar 2 q) true :=
  fullLegacy BaseExamples.proofIrrelevance

theorem compareUnitVariables : Core.DefEq rowEnv { rowDeclarations with toDeclarations := unitDeclarations }
    (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true ∧
    Recursive.UsesStructure rowEnv { rowDeclarations with toDeclarations := unitDeclarations }
      .unit (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true :=
  by
  let root := Recursive.structureRoot (ds := { rowDeclarations with toDeclarations := unitDeclarations }) BaseExamples.compareUnitVariables
  obtain ⟨inputs,row,premises⟩ := root
  exact ⟨.step inputs (.core (.structureEq row)) premises, ⟨inputs,row,premises⟩⟩

end VLean.Core.Examples
