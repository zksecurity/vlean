import Proof.EndToEnd.ModelTransfer.Constant
import Proof.TermAdmission.PublicQuotientModel

/-! The admitted quotient constant and the consumer's constant are the same
pinned record at different universe names. A record mentions its own name,
equality, and the members of the package that precede it. A renaming that
fixes these names maps one record to the other. It can move the names of the
later members, which the consumer may not have submitted. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.EndToEnd
open Core.Admission TermAdmission TermAdmission.PublicRename

open ConLeche in
/-- Rename a pinned record. The hypotheses cover only the names that occur in
the record of this kind. -/
theorem renameQuotient (names levels : Name → Name) (kind : QuotKind) (ps : List Name)
    (notSound : kind ≠ .sound)
    (len : ps.length = (quotPin kind).toConstantVal.levelParams.length)
    (own : names (quotPin kind).name = (quotPin kind).name)
    (eqFixed : names eqName = eqName)
    (former : kind ≠ .type → names quotName = quotName)
    (ctor : kind = .lift ∨ kind = .ind → names quotMkName = quotMkName) :
    renameConstantInfo names levels ((quotPin kind).atLps ps) =
      (quotPin kind).atLps (ps.map levels) := by
  cases kind
  case sound => contradiction
  all_goals
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first
      | (exfalso; revert len; simp [quotPin, BasisKind.decls, quotBasis, QuotKind.slot, quotA,
          quotMkA, quotLiftA, quotIndA, ConstantInfo.toConstantVal, BasisDSL.uN, BasisDSL.vN]; done)
      | skip
  case type =>
    have own : names quotName = quotName := own
    simp (config := {decide := true}) [quotPin, BasisKind.decls, quotBasis, QuotKind.slot,
      quotA, ConstantInfo.atLps, ConstantVal.atLps, renameConstantInfo, renameConstantVal,
      renameExpr, renameLevel, ConstantInfo.toConstantVal, BasisDSL.piI, BasisDSL.pi, BasisDSL.piA,
      BasisDSL.srt, BasisDSL.prop, BasisDSL.bv, quotRel, BasisDSL.u, BasisDSL.uN, BasisDSL.bn,
      Expr.instantiateLevelParams, Level.subst, Level.subst.go, own]
  all_goals
    have former := former (by decide)
  case ctor =>
    have own : names quotMkName = quotMkName := own
    simp (config := {decide := true}) [quotPin, BasisKind.decls, quotBasis, QuotKind.slot,
      quotMkA, ConstantInfo.atLps, ConstantVal.atLps, renameConstantInfo, renameConstantVal,
      renameExpr, renameLevel, ConstantInfo.toConstantVal, BasisDSL.piI, BasisDSL.pi, BasisDSL.piA,
      BasisDSL.ap2, BasisDSL.cnst, BasisDSL.srt, BasisDSL.prop, BasisDSL.bv, quotRel, BasisDSL.u,
      BasisDSL.uN, BasisDSL.bn, Expr.instantiateLevelParams, Level.subst, Level.subst.go,
      own, former]
  all_goals
    have ctor := ctor (by decide)
  case lift =>
    have own : names quotLiftName = quotLiftName := own
    simp (config := {decide := true}) [quotPin, BasisKind.decls, quotBasis, QuotKind.slot,
      quotLiftA, ConstantInfo.atLps, ConstantVal.atLps, RecRuleFire.atLps, renameConstantInfo,
      renameConstantVal, renameRecRule, renameRecRuleFire, renameExpr, renameLevel,
      ConstantInfo.toConstantVal, BasisDSL.piI, BasisDSL.pi, BasisDSL.piA, BasisDSL.ap2,
      BasisDSL.ap3, BasisDSL.cnst, BasisDSL.srt, BasisDSL.prop, BasisDSL.bv, BasisDSL.lm,
      BasisDSL.ruleAt, quotRel, quotLiftF, quotLiftH, BasisDSL.u, BasisDSL.v, BasisDSL.uN,
      BasisDSL.vN, BasisDSL.bn, Expr.instantiateLevelParams, Level.subst, Level.subst.go,
      own, former, ctor, eqFixed]
  case ind =>
    have own : names quotIndName = quotIndName := own
    simp (config := {decide := true}) [quotPin, BasisKind.decls, quotBasis, QuotKind.slot,
      quotIndA, ConstantInfo.atLps, ConstantVal.atLps, RecRuleFire.atLps, renameConstantInfo,
      renameConstantVal, renameRecRule, renameRecRuleFire, renameExpr, renameLevel,
      ConstantInfo.toConstantVal, BasisDSL.piI, BasisDSL.pi, BasisDSL.piA, BasisDSL.ap2,
      BasisDSL.ap3, BasisDSL.cnst, BasisDSL.srt, BasisDSL.prop, BasisDSL.bv, BasisDSL.lm,
      BasisDSL.ruleAt, quotRel, quotIndMotive, quotIndMk, BasisDSL.u, BasisDSL.uN, BasisDSL.bn,
      Expr.instantiateLevelParams, Level.subst, Level.subst.go, own, former, ctor]

/-- An admitted quotient entry supplies the record of the same kind. -/
theorem matchPublishedQuotient {history : List Declaration} {q : QuotientEntry}
    {cv : ConLeche.ConstantVal} {names : ConLeche.Name → ConLeche.Name}
    (mem : Declaration.quotient q ∈ history)
    (pin : cv = (ConLeche.quotPin q.quotKind).toConstantVal)
    (own : names (ConLeche.quotPin q.quotKind).name = (ConLeche.quotPin q.quotKind).name)
    (eqFixed : names ConLeche.eqName = ConLeche.eqName)
    (former : q.quotKind ≠ .type → names ConLeche.quotName = ConLeche.quotName)
    (ctor : q.quotKind = .lift ∨ q.quotKind = .ind →
      names ConLeche.quotMkName = ConLeche.quotMkName) :
    ∃ src ∈ ConLeche.constantsOf (translate history),
      ConstantMatch names src (ConLeche.quotAt q.quotKind cv) := by
  have notSound : q.quotKind ≠ .sound := by
    rcases q with ⟨_, part, _, _, _⟩
    cases part <;> simp [QuotientEntry.quotKind]
  let ps := universeNames (if q.part = .lift then 2 else 1)
  have len : ps.length = (ConLeche.quotPin q.quotKind).toConstantVal.levelParams.length :=
    (universeNames_length _).trans (quotientArity q)
  have sourceLevels : ((ConLeche.quotPin q.quotKind).atLps ps).toConstantVal.levelParams = ps := by
    rw [ConLeche.Verify.atLps_cv]; rfl
  have targetLevels :
      (ConLeche.quotAt q.quotKind cv).toConstantVal.levelParams = cv.levelParams := by
    rw [ConLeche.quotAt, ConLeche.Verify.atLps_cv]; rfl
  have align : ps.length = cv.levelParams.length := by rw [len, pin]
  refine ⟨(ConLeche.quotPin q.quotKind).atLps ps, ?_, ?_⟩
  · refine List.mem_flatMap.mpr ⟨inputQuotient (inputNames history) q, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨.quotient q, List.mem_reverse.mpr mem, rfl⟩
    · exact List.mem_singleton.mpr rfl
  · refine ⟨quotPin_levelsDefined _ _ len, ?_, ?_, ?_, ?_⟩
    · rw [sourceLevels]; exact universeNames_nodup _
    · rw [targetLevels, pin]
      revert notSound
      cases q.quotKind <;> decide
    · rw [sourceLevels, targetLevels, align]
    · rw [sourceLevels, targetLevels, renameQuotient _ _ _ _ notSound len own eqFixed former ctor,
        renameParams_map (universeNames_nodup _) align, ConLeche.quotAt]

end VLean.EndToEnd
