#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
ELAN_TOOLCHAIN=$(cat fv/lean-toolchain)
export ELAN_TOOLCHAIN
if [[ "$#" == 1 && "$1" == --check ]]; then
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    mkdir -p "$tmp/tests/lean" "$tmp/expected"
    cp tests/lean/*.lean "$tmp/tests/lean/"
    cp tests/lean/*.ndjson tests/lean/*.out "$tmp/expected/"
    cd "$tmp"
elif [[ "$#" != 0 ]]; then
    echo "usage: $0 [--check]" >&2
    exit 2
fi
export LEAN_PATH="$PWD/tests/lean${LEAN_PATH:+:$LEAN_PATH}"
exporter="${VLEAN_EXPORTER:-$(lean --print-prefix)/bin/leanexport}"
lean tests/lean/PhaseA.lean -o tests/lean/PhaseA.olean
"$exporter" PhaseA -- baseP baseProof polyId deltaId letId idProof useAxiom propAlias throughDelta throughLet > tests/lean/PhaseA.ndjson
"$exporter" PhaseA -- baseProof > tests/lean/PhaseBase.ndjson
"$exporter" PhaseA -- idProof > tests/lean/IdProof.ndjson
lean tests/lean/PhaseThird.lean -o tests/lean/PhaseThird.olean
"$exporter" PhaseThird -- topP > tests/lean/PhaseThird.ndjson
lean tests/lean/JudgmentBoundary.lean -o tests/lean/JudgmentBoundary.olean
"$exporter" JudgmentBoundary -- judgmentSeed JudgmentIndex > tests/lean/JudgmentBoundary.ndjson
"$exporter" Init -- Quot Quot.mk Quot.ind Quot.lift > tests/lean/QuotBase.ndjson
lean tests/lean/Excluded.lean -o tests/lean/Excluded.olean
"$exporter" Excluded -- hiddenLiteral > tests/lean/Excluded.ndjson
"$exporter" Init -- optParam autoParam outParam semiOutParam eagerReduce > tests/lean/KernelNames.ndjson
"$exporter" Init -- id Function.comp Function.const Eq.symm Eq.trans > tests/lean/InitSelected.ndjson
"$exporter" Init -- OrElse.recOn HAnd.noConfusionType Std.Rci.size.eq_1 compareLex.eq_1 > tests/lean/InitRecorderFailures.ndjson
"$exporter" Init -- Vector.attach_mk > tests/lean/VectorAttach.ndjson
lean tests/lean/TheoremUniverses.lean -o tests/lean/TheoremUniverses.olean
"$exporter" TheoremUniverses -- usesReversed fixedBody > tests/lean/TheoremUniverses.ndjson
lean tests/lean/FoldedProjection.lean -o tests/lean/FoldedProjection.olean
"$exporter" FoldedProjection -- projection_keeps_match_folded folded_match_equals_projection > tests/lean/FoldedProjection.ndjson
"$exporter" Init -- exists_true_left > tests/lean/ExistsTrueLeft.ndjson
lean tests/lean/EtaDomain.lean -o tests/lean/EtaDomain.olean
"$exporter" EtaDomain -- witness > tests/lean/EtaDomain.ndjson
lean tests/lean/AnnotatedDirect.lean -o tests/lean/AnnotatedDirect.olean
"$exporter" AnnotatedDirect -- DefaultNat NatListField DirectWrapped IndexedWrapped EmptyWrapper Nat.addX > tests/lean/AnnotatedDirect.ndjson
lean tests/lean/InductiveAdmission.lean -o tests/lean/InductiveAdmission.olean
"$exporter" InductiveAdmission -- Nat Bool Eq Prod Empty PEmpty False True LeftTree RightTree SmallChoice eliminateEmpty Chain PropCycle NatBox UniverseBox And Exists IndexedField Acc BranchPair List Or FamilyEmpty VecLike LeftIndex RightIndex LeftProp RightProp MaxLeft MaxRight ConvLeft ConvRight ReducedShape ReducedField ErasedField AxiomLeft AxiomRight AnnotatedField AnnotatedRec AnnotatedIndex computedValue ComputedIndex computedListValue computedTruth computedIdentity Ticket convertedTicketValue Package.carrier Package.value packageValue computedProjection ProofPackage.witness ProofPackage.identity packageEta computedFromPackage > tests/lean/InductiveAdmission.ndjson
lean tests/lean/NestedAdmission.lean -o tests/lean/NestedAdmission.olean
"$exporter" NestedAdmission -- Rose ArrayRose Layers Repeated RankedRose LeftNested RightNested ReflexiveRose NestedProp TwoParameters NestedAxiom LevelZero LevelSame LevelUnit LevelAbsorb LevelOffset LevelZeroMax LevelZeroRight Rose.leaf_isLeaf Rose.node_nil_isBare SiteRose LetRose SpecialRose > tests/lean/NestedAdmission.ndjson
lean tests/lean/LiteralAdmission.lean -o tests/lean/LiteralAdmission.olean
"$exporter" LiteralAdmission -- LiteralIndex StringIndex computedLiteralIndex literalZeroIndex literalSuccessorIndex literalBleTrue literalBleFalse literalPower literalBleEqual > tests/lean/LiteralAdmission.ndjson
lean tests/lean/NatArithmetic.lean -o tests/lean/NatArithmetic.olean
"$exporter" NatArithmetic -- literalBeqTrue literalBeqFalse literalSub literalSubTrunc literalMul literalDiv literalMod literalGcd literalLand literalLor literalXor literalPow literalShiftL literalShiftR pinDiv pinBeqGreater pinDivZero pinModZero pinGcdLeft pinGcdRight pinShiftLeftZero pinShiftRightZero pinPowBase > tests/lean/NatArithmetic.ndjson
lean tests/lean/QuotientCases.lean -o tests/lean/QuotientCases.olean
"$exporter" QuotientCases -- quotIndMajor wrongQuot quotLiftTail > tests/lean/QuotientCases.ndjson
lean tests/lean/Step6String.lean -o tests/lean/Step6String.olean
"$exporter" Step6String -- stringEmptyEq stringScalarsEq stringIota String.toByteArray_empty stringLength1 stringLength6 stringLength7 stringLength14 stringLength15 stringRightAlias > tests/lean/Step6String.ndjson
lean tests/lean/PowGuard.lean -o tests/lean/PowGuard.olean
"$exporter" PowGuard -- powGuard > tests/lean/PowGuard.ndjson
lean tests/lean/NestedNames.lean -o tests/lean/NestedNames.olean
"$exporter" NestedNames -- NestedNameField Allowed._nested.value > tests/lean/NestedNames.ndjson
lean tests/lean/NestedTwins.lean -o tests/lean/NestedTwins.olean
"$exporter" NestedTwins -- Rose TwinA TwinB Outer UsesRose > tests/lean/NestedTwins.ndjson
lean tests/lean/NestedConstructorNames.lean -o tests/lean/NestedConstructorNames.olean
"$exporter" NestedConstructorNames -- T > tests/lean/NestedConstructorNames.ndjson
lean tests/lean/MetadataPositions.lean -o tests/lean/MetadataPositions.olean
"$exporter" MetadataPositions -- MetadataUnit metadataValue MetadataField Eq Quot > tests/lean/MetadataPositions.ndjson
lean tests/lean/MetadataAnnotation.lean
lean tests/lean/ReducibilityHints.lean
lean tests/lean/NatGuards.lean -o tests/lean/NatGuards.olean
"$exporter" NatGuards -- addOne powSucc axiomAdd recAdd projAdd lengthCons iotaSucc smallGuard powBaseMax shiftZeroHuge bigPower bigPowerRefl iotaSuccPoly > tests/lean/NatGuards.ndjson
"$exporter" NatGuards -- natGuard natGuardValue myPowGuard > tests/lean/NatGuardCopies.ndjson
lean tests/lean/NestedShadowCapture.lean -o tests/lean/NestedShadowCapture.olean
"$exporter" NestedShadowCapture -- CapS CapT CapT2 capGood capBad > tests/lean/NestedShadowCapture.ndjson
lean tests/lean/NestedSharedFamily.lean -o tests/lean/NestedSharedFamily.olean
"$exporter" NestedSharedFamily -- ShT1 ShT2 > tests/lean/NestedSharedFamily.ndjson
lean tests/lean/NestedApart.lean -o tests/lean/NestedApart.olean
"$exporter" NestedApart -- ApConsts ApSpine ApHeads ApLengths ApFv1 ApFvConst ApConstApp ApLevels ApAlias > tests/lean/NestedApart.ndjson
lean tests/lean/NestedProducerShapes.lean -o tests/lean/NestedProducerShapes.olean
"$exporter" NestedProducerShapes -- IdxRose OptRose DepRose ParRose DirRose VoidRose > tests/lean/NestedProducerShapes.ndjson
lean tests/lean/NestedCoverage.lean -o tests/lean/NestedCoverage.olean
"$exporter" NestedCoverage -- DeepRose StrRose NatRose > tests/lean/NestedCoverage.ndjson
lean tests/lean/NatGuardResidual.lean -o tests/lean/NatGuardResidual.olean
"$exporter" NatGuardResidual -- revPowDecl revReport revReportDef revOld revF revI revIIa revIIb revG revIIc revIrrel revId revRedB revProj revEta > tests/lean/NatGuardResidual.ndjson
lean tests/lean/NatGuardOpen.lean -o tests/lean/NatGuardOpen.olean
"$exporter" NatGuardOpen -- revFreeVar revFreeVarMul revId2 revOpenAdd10 revOpenAdd100 revOpenAdd1000 > tests/lean/NatGuardOpen.ndjson
lean tests/lean/NatGuardKernel.lean
lean tests/lean/NatGuardOrder.lean -o tests/lean/NatGuardOrder.olean
"$exporter" NatGuardOrder -- ordPowDecl ordEager ordEagerBig ordOpenArg ordEqRec ordEqRecBig ordThmBody ordThmMajor ordAndRec ordAccRec ordQuotLift ordPartialRec ordDrop ordDropFvar > tests/lean/NatGuardOrder.ndjson
lean tests/lean/NatGuardVerify.lean -o tests/lean/NatGuardVerify.olean
"$exporter" NatGuardVerify -- verPowDecl verUnitApp verUgDecl verUnitDelta verFgDecl verEtaDelta verKReduces verLet verLamA verLamB verLam verPrefixCtl verPrefixL verPrefixR verPrefix verUnitDeltaOpaque > tests/lean/NatGuardVerify.ndjson
lean tests/lean/NatGuardVerifyKernel.lean
lean tests/lean/RecursorShapesKernel.lean > tests/lean/RecursorShapesKernel.out

if [[ "$#" == 1 ]]; then
    diff -qr -x '*.lean' -x '*.olean' expected tests/lean
fi
