import Proof.CoreExamples.BaseExamples
import Proof.CoreSoundness.BaseEquivalence
import Proof.CoreExamples.Inversion

set_option autoImplicit false
namespace VLean.Core.Examples
open CoreSoundness.Recursive (legacy rawFullOfLegacy)

theorem betaIdentity :
    Circuit.Red env rowDeclarations (.app identity propSort) propSort :=
  rawFullOfLegacy BaseExamples.betaIdentity

theorem deltaProp :
    Circuit.Red env rowDeclarations (.const 0 []) propSort :=
  rawFullOfLegacy BaseExamples.deltaProp

theorem checkIdentity :
    Circuit.Check env rowDeclarations identity identityType :=
  rawFullOfLegacy BaseExamples.checkIdentity

theorem inferIdentityApp :
    Circuit.Infer env rowDeclarations (.app identity propSort) typeSort :=
  rawFullOfLegacy BaseExamples.inferIdentityApp

theorem deltaEquality :
    Circuit.DefEq env rowDeclarations (.const 0 []) propSort true :=
  rawFullOfLegacy BaseExamples.deltaEquality

theorem etaFunction :
    let f := Expr.fvar 0 (.pi propSort propSort)
    Circuit.DefEq env rowDeclarations (.lam (.const 0 []) (.app f (.bvar 0))) f true :=
  rawFullOfLegacy BaseExamples.etaFunction

theorem binderEquality :
    let a := Expr.const 0 []
    let leftBody := Expr.letE a (.bvar 0) (.bvar 0)
    let z := Expr.fvar 0 a
    Inst leftBody [z] 0 (.letE a z (.bvar 0)) ∧
      Inst (.bvar 0) [z] 0 z ∧
      Circuit.DefEq env rowDeclarations (.lam a leftBody) (.lam propSort (.bvar 0)) true :=
  ⟨BaseExamples.binderEquality.1,BaseExamples.binderEquality.2.1,rawFullOfLegacy BaseExamples.binderEquality.2.2⟩

theorem proofIrrelevance :
    let p := Expr.fvar 0 propSort
    let q := Expr.letE propSort p (.bvar 0)
    Circuit.DefEq env rowDeclarations (.fvar 1 p) (.fvar 2 q) true :=
  rawFullOfLegacy BaseExamples.proofIrrelevance

theorem normalizeIMax :
    LNorm (.imax .zero .zero) .zero :=
  BaseExamples.normalizeIMax

theorem constantLevels :
    Circuit.DefEq env rowDeclarations (.const 1 [.imax .zero .zero]) (.const 1 [.zero]) true :=
  rawFullOfLegacy BaseExamples.constantLevels

theorem noOutOfBounds (out : Expr) :
    ¬ Inst (.bvar 1) [propSort] 0 out :=
  BaseExamples.noOutOfBounds out

theorem noSortReduction (out : Expr) :
    ¬ Circuit.Red env rowDeclarations propSort out :=
  fun step => Inversion.noSort step

theorem inferUniverseArgument :
    Circuit.Infer env rowDeclarations (.const 1 [.zero]) propSort :=
  rawFullOfLegacy BaseExamples.inferUniverseArgument

theorem checkConvertibleArgument :
    Circuit.Check env rowDeclarations (.app (.fvar 0 (.pi propSort propSort)) (.fvar 1 (.const 0 []))) propSort :=
  rawFullOfLegacy BaseExamples.checkConvertibleArgument

theorem nonStrictDefinitionEquality :
    Circuit.DefEq env rowDeclarations (.const 0 []) (.const 0 []) false :=
  rawFullOfLegacy BaseExamples.nonStrictDefinitionEquality

theorem checkConstantTypes :
    Circuit.Check env rowDeclarations (.const 0 []) typeSort ∧ Circuit.Check env rowDeclarations (.const 1 [.zero]) propSort :=
  ⟨rawFullOfLegacy BaseExamples.checkConstantTypes.1,rawFullOfLegacy BaseExamples.checkConstantTypes.2⟩

theorem dependentLambda :
    let f := Expr.fvar 0 (.pi propSort (.bvar 0))
    let body := Expr.app f (.bvar 0)
    Circuit.Check env rowDeclarations (.lam propSort body) (.pi propSort (.bvar 0)) ∧
      Circuit.Infer env rowDeclarations (.lam propSort body) (.pi propSort (.bvar 0)) :=
  ⟨rawFullOfLegacy BaseExamples.dependentLambda.1,rawFullOfLegacy BaseExamples.dependentLambda.2⟩

theorem abstractUnderLambda :
    let x := Expr.fvar 0 propSort
    Abs (.lam propSort x) [x] 0 0 (.lam propSort (.bvar 1)) :=
  BaseExamples.abstractUnderLambda

theorem instantiateUnderLambda :
    Inst (.lam propSort (.bvar 1)) [typeSort] 0 (.lam propSort typeSort) :=
  BaseExamples.instantiateUnderLambda

theorem checkProduct :
    Circuit.Check env rowDeclarations (.pi propSort propSort) typeSort :=
  rawFullOfLegacy BaseExamples.checkProduct

theorem checkLet :
    Circuit.Check env rowDeclarations (.letE typeSort propSort (.bvar 0)) typeSort :=
  rawFullOfLegacy BaseExamples.checkLet

theorem equivalentSorts :
    Circuit.DefEq env rowDeclarations (.sort (.imax .zero .zero)) propSort true :=
  rawFullOfLegacy BaseExamples.equivalentSorts

theorem equivalentProducts :
    Circuit.DefEq env rowDeclarations (.pi (.sort (.imax .zero .zero)) (.bvar 0)) (.pi propSort (.bvar 0)) true :=
  rawFullOfLegacy BaseExamples.equivalentProducts

theorem reflexiveLambda : Circuit.DefEq env rowDeclarations identity identity true :=
  rawFullOfLegacy BaseExamples.reflexiveLambda

theorem terminalBeta : Circuit.DefEq env rowDeclarations (.app identity propSort) propSort false :=
  rawFullOfLegacy BaseExamples.terminalBeta

theorem checkTwoLimbNatural : Circuit.Check natEnv rowDeclarations (.natLit 16777216) (.const 0 []) :=
  rawFullOfLegacy BaseExamples.checkTwoLimbNatural

theorem inferZeroLiteral : Circuit.Infer natEnv rowDeclarations (.natLit 0) (.const 0 []) :=
  rawFullOfLegacy BaseExamples.inferZeroLiteral

theorem checkUnicodeString : Circuit.Check stringEnv rowDeclarations (.strLit "λ") (.const 0 []) :=
  rawFullOfLegacy BaseExamples.checkUnicodeString

theorem inferUnicodeString : Circuit.Infer stringEnv rowDeclarations (.strLit "λ") (.const 0 []) :=
  rawFullOfLegacy BaseExamples.inferUnicodeString

theorem compareUnicodeString : Circuit.DefEq stringEnv rowDeclarations (.strLit "λ")
    (.app (.const 1 []) (charCons 'λ' charNil)) true :=
  rawFullOfLegacy BaseExamples.compareUnicodeString

theorem instantiateProjection : Inst (.proj 2 3 (.bvar 0)) [propSort] 0 (.proj 2 3 propSort) :=
  BaseExamples.instantiateProjection

theorem compareFreeProjection :
    Circuit.DefEq env rowDeclarations (.proj 2 3 (.fvar 0 propSort)) (.proj 2 3 (.fvar 0 propSort)) true :=
  rawFullOfLegacy BaseExamples.compareFreeProjection

theorem cheapProjection : Circuit.Normal natEnv rowDeclarations (.proj 2 3 (.const 7 [])) 1 :=
  rawFullOfLegacy BaseExamples.cheapProjection

theorem oneEtaField : StructureRows.EtaFields (Circuit.DefEq env rowDeclarations) 3 (.fvar 0 propSort) true
    [.proj 3 0 (.fvar 0 propSort)] :=
  by
  exact .eta_fields_snoc _ _ .eta_fields_nil (fun _ => rfl) (fun ne => (ne rfl).elim)

theorem universeEtaData : StructureRows.EtaData (Circuit.Infer env rowDeclarations) (Circuit.Red env rowDeclarations) propSort :=
  by
  exact .eta_data _ ⟨typeSort,.succ .zero,rawFullOfLegacy (f := .infer _ _) (Infer.infer_sort _ ⟨rfl,rfl⟩),Or.inl rfl,rfl⟩

theorem partialRecursor : Circuit.Normal recEnv rowDeclarations (.const 8 []) 2 :=
  rawFullOfLegacy BaseExamples.partialRecursor

theorem partialAppliedRecursor : Circuit.Normal recEnv rowDeclarations (.app (.const 8 []) propSort) 1 :=
  rawFullOfLegacy BaseExamples.partialAppliedRecursor

theorem reduceQuotientInd : Circuit.Red quotEnv rowDeclarations quotIndCall (.app identity typeSort) ∧
    Recursive.Rooted (Recursive.FullRow quotEnv rowDeclarations) (fun inputs =>
      QuotientRows.Reduction quotEnv (Recursive.Red inputs) (Recursive.DefEq inputs) .ind quotIndCall (.app identity typeSort)) :=
  by
  exact ⟨.step (legacy false quotEnv) (.ind BaseExamples.reduceQuotientInd) (fun _ => rawFullOfLegacy),
    legacy false quotEnv,BaseExamples.reduceQuotientInd,fun _ => rawFullOfLegacy⟩

theorem partialQuotientInd : Circuit.Normal quotEnv rowDeclarations (.const 0 [.zero]) 1 :=
  rawFullOfLegacy BaseExamples.partialQuotientInd

theorem reduceSuccessorLiteral : Circuit.Red natConstructorEnv rowDeclarations (.app (.const 2 []) (.natLit 1)) (.natLit 2) :=
  rawFullOfLegacy BaseExamples.reduceSuccessorLiteral

theorem addWithCarry :
    Circuit.Red primitiveEnv rowDeclarations (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) (.natLit 16777216) :=
  rawFullOfLegacy BaseExamples.addWithCarry

theorem compareUnequalNaturals :
    Circuit.Red primitiveEnv rowDeclarations (Primitive.app₂ 4 (.natLit 1) (.natLit 2)) (.const 6 []) :=
  rawFullOfLegacy BaseExamples.compareUnequalNaturals

theorem multiplyLiterals : Circuit.Red arithmeticEnv rowDeclarations (Primitive.app₂ 8 (.natLit 3) (.natLit 5)) (.natLit 15) :=
  rawFullOfLegacy BaseExamples.multiplyLiterals

theorem levelSignsAndParameters : Zero (.imax (.param 0) .zero) ∧ Pos (.succ .zero) ∧
    LevelParams [.param 2] 2 :=
  BaseExamples.levelSignsAndParameters

theorem powerWithinCap : Circuit.Red arithmeticEnv rowDeclarations (Primitive.app₂ 9 (.natLit 2) (.natLit 2)) (.natLit 4) :=
  rawFullOfLegacy BaseExamples.powerWithinCap

theorem unfoldStuckAddition :
    Circuit.Red fallbackEnv rowDeclarations (Primitive.app₂ 3 (.fvar 0 (.const 0 [])) (.natLit 1))
      (.app (.app fallbackBody (.fvar 0 (.const 0 []))) (.natLit 1)) :=
  rawFullOfLegacy BaseExamples.unfoldStuckAddition

theorem stuckSuccessorEvidence :
    Circuit.NatSafe natConstructorEnv rowDeclarations (.app (.const 2 []) (.fvar 0 (.const 0 []))) (.fvar 0 (.const 0 [])) ∧
    Circuit.Normal natConstructorEnv rowDeclarations (.app (.const 2 []) (.fvar 0 (.const 0 []))) 2 :=
  ⟨rawFullOfLegacy BaseExamples.stuckSuccessorEvidence.1,rawFullOfLegacy BaseExamples.stuckSuccessorEvidence.2⟩

theorem comparePrimitiveApplications :
    Circuit.DefEq primitiveEnv rowDeclarations (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1))
      (Primitive.app₂ 3 (.natLit 16777215) (.natLit 1)) true :=
  rawFullOfLegacy BaseExamples.comparePrimitiveApplications

theorem projectFirstField : Circuit.Red rowEnv rowDeclarations (.proj 10 0 (.app (.const 9 []) propSort)) propSort ∧
    Recursive.ProjectionRoot rowEnv rowDeclarations (fun _ => Recursive.transcribedFull) .field
      (.proj 10 0 (.app (.const 9 []) propSort)) propSort :=
  by
  exact ⟨.step (legacy false rowEnv) (.core (.reduce BaseExamples.projectFirstField)) (fun _ => rawFullOfLegacy),
    legacy false rowEnv,BaseExamples.projectFirstField,fun _ => rawFullOfLegacy⟩

theorem fireSingleRecursorItem : Circuit.Red rowEnv rowDeclarations
    (.app (.app (.const 8 []) typeSort) (.app (.const 9 []) propSort)) (.app (.app identity typeSort) propSort) ∧
    Recursive.Rooted (Recursive.FullRow rowEnv rowDeclarations) (fun inputs =>
      RecursorRows.ReductionAt rowEnv rowDeclarations (Recursive.iotaBuses rowDeclarations inputs (fun _ _ => True)) .ordinary
        (.app (.app (.const 8 []) typeSort) (.app (.const 9 []) propSort)) (.app (.app identity typeSort) propSort)) :=
  by
  suffices root : Recursive.Rooted (Recursive.FullRow rowEnv rowDeclarations) (fun inputs =>
      RecursorRows.ReductionAt rowEnv rowDeclarations (Recursive.iotaBuses rowDeclarations inputs (fun _ _ => True)) .ordinary
        (.app (.app (.const 8 []) typeSort) (.app (.const 9 []) propSort)) (.app (.app identity typeSort) propSort)) by
    obtain ⟨inputs,row,der⟩ := root
    exact ⟨.step inputs (.iota row) der,inputs,row,der⟩
  refine ⟨Recursive.Full rowEnv rowDeclarations,?_,fun _ h => h⟩
  let major := Expr.app (.const 9 []) propSort
  let w : RecursorRows.Row := ⟨8,9,2,0,[],[],[typeSort],[],[],major,major,[],[propSort],identity,identity⟩
  apply RecursorRows.ReductionWith.red_iota _ _ w _ (.inl rfl) ⟨rfl,rfl,rfl,rfl⟩ (by change 0 = 15 → _; intro h; contradiction)
    (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) _ trivial ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,.spine_app _ _ _ [typeSort] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))),
      rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,.linsts_skip _ _ rfl rfl,rfl⟩

theorem rejectOversizeLiteral (source : Environment) (n : Nat) (ty : Expr)
    (oversize : 64 * 16777216 ≤ n.log2) : ¬ Circuit.Check source rowDeclarations (.natLit n) ty :=
  fun step => Inversion.literalCap oversize step

theorem compareUnfoldedPrimitive : Circuit.DefEq fallbackEnv rowDeclarations (.const 3 []) fallbackBody false :=
  rawFullOfLegacy BaseExamples.compareUnfoldedPrimitive

theorem unfoldRightOperand :
    Circuit.Red fallbackEnv rowDeclarations (Primitive.app₂ 3 (.natLit 1) (.fvar 0 (.const 0 [])))
      (.app (.app fallbackBody (.natLit 1)) (.fvar 0 (.const 0 []))) :=
  rawFullOfLegacy BaseExamples.unfoldRightOperand

theorem compareReducedPrimitive :
    Circuit.DefEq natConstructorEnv rowDeclarations (.natLit 2) (.app (.const 2 []) (.natLit 1)) true :=
  rawFullOfLegacy BaseExamples.compareReducedPrimitive

theorem compareUnitVariables : Circuit.DefEq rowEnv { rowDeclarations with toDeclarations := unitDeclarations }
    (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true ∧
    Recursive.StructureRoot rowEnv { rowDeclarations with toDeclarations := unitDeclarations }
      (fun _ => Recursive.transcribedFull) .unit (.fvar 0 (.const 10 [])) (.fvar 1 (.const 10 [])) true :=
  by
  exact ⟨.step (legacy false rowEnv) (.core (.structureEq BaseExamples.compareUnitVariables)) (fun _ => rawFullOfLegacy),
    legacy false rowEnv,BaseExamples.compareUnitVariables,fun _ => rawFullOfLegacy⟩

end VLean.Core.Examples
