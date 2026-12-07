import Proof.TermAdmission.PublicTermModel
import ConLeche.Verify.EnvWF
import ConLeche.Model.IsModelBridge

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness PublicRename
open ConLeche.SetTheory ConLeche.Model

open ConLeche in
/-- A renaming that fixes the package's names renames a pin at some level-parameter names
to the same pin at the renamed names. -/
theorem renameQuotPin (c ren : ConLeche.Name → ConLeche.Name)
    (hq : c quotName = quotName) (hm : c quotMkName = quotMkName)
    (hl : c quotLiftName = quotLiftName) (hi : c quotIndName = quotIndName)
    (he : c eqName = eqName) (hs : c quotSoundName = quotSoundName) (k : QuotKind)
    (ps : List ConLeche.Name) (len : ps.length = (quotPin k).toConstantVal.levelParams.length) :
    renameConstantInfo c ren ((quotPin k).atLps ps) = (quotPin k).atLps (ps.map ren) := by
  cases k <;> (rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first
    | (exfalso; revert len; simp [quotPin, BasisKind.decls, quotBasis, QuotKind.slot, quotA, quotMkA,
        quotLiftA, quotIndA, quotSoundA, ConstantInfo.toConstantVal, BasisDSL.uN, BasisDSL.vN]; done)
    | skip)
  all_goals simp (config := {decide := true}) [quotPin, BasisKind.decls, quotBasis, QuotKind.slot,
    quotA, quotMkA, quotLiftA, quotIndA, quotSoundA, ConstantInfo.atLps, ConstantVal.atLps,
    RecRuleFire.atLps, renameConstantInfo, renameConstantVal, renameRecRule, renameRecRuleFire,
    renameExpr, renameLevel, ConstantInfo.toConstantVal, BasisDSL.piI, BasisDSL.pi, BasisDSL.piA,
    BasisDSL.ap2, BasisDSL.ap3, BasisDSL.cnst, BasisDSL.srt, BasisDSL.prop, BasisDSL.bv, BasisDSL.lm,
    BasisDSL.ruleAt, quotRel, quotLiftF, quotLiftH, quotIndMotive, quotIndMk, BasisDSL.u, BasisDSL.v,
    BasisDSL.uN, BasisDSL.vN, BasisDSL.bn, Expr.instantiateLevelParams, Level.subst, Level.subst.go,
    hq, hm, hl, hi, he, hs]

open ConLeche in
/-- A pin at any level-parameter names mentions only those names. -/
theorem quotPin_levelsDefined (k : QuotKind) (ps : List ConLeche.Name)
    (len : ps.length = (quotPin k).toConstantVal.levelParams.length) :
    LevelsDefined ((quotPin k).atLps ps) := by
  cases k <;> (rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first
    | (exfalso; revert len; simp [quotPin, BasisKind.decls, quotBasis, QuotKind.slot, quotA, quotMkA,
        quotLiftA, quotIndA, quotSoundA, ConstantInfo.toConstantVal, BasisDSL.uN, BasisDSL.vN]; done)
    | skip)
  all_goals simp (config := {decide := true}) [LevelsDefined, quotPin, BasisKind.decls, quotBasis,
    QuotKind.slot, quotA, quotMkA, quotLiftA, quotIndA, quotSoundA, ConstantInfo.atLps,
    ConstantVal.atLps, RecRuleFire.atLps, ConstantInfo.toConstantVal, BasisDSL.piI, BasisDSL.pi,
    BasisDSL.piA, BasisDSL.ap2, BasisDSL.ap3, BasisDSL.cnst, BasisDSL.srt, BasisDSL.prop, BasisDSL.bv,
    BasisDSL.lm, BasisDSL.ruleAt, quotRel, quotLiftF, quotLiftH, quotIndMotive, quotIndMk, BasisDSL.u,
    BasisDSL.v, BasisDSL.uN, BasisDSL.vN, BasisDSL.bn, Expr.instantiateLevelParams, Level.subst,
    Level.subst.go, Expr.allLevelParamsDefined, Level.allParamsDefined]

theorem quotientArity (q : QuotientEntry) :
    (if q.part = .lift then 2 else 1) = (ConLeche.quotPin q.quotKind).toConstantVal.levelParams.length := by
  rcases q with ⟨_, k, _, _, _⟩
  cases k <;> rfl

theorem HistoryModel.modelOfPublicQuotient (V : Type _) [ConLeche.SetTheory V]
    {ds Γ n a base} (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ)
    (unprotected : NestedUnprotected ds)
    {q : QuotientEntry} (mem : Declaration.quotient q ∈ ds) {c : ConLeche.ConstantInfo}
    (output : c ∈ (inputQuotient (inputNames ds) q).constants) :
    ConLeche.ModelOf (publicValuation V ds n s.model.normalize.M) c := by
  obtain ⟨ci,hit,hh,reads⟩ := s.normalizedInterprets.2.2.2.1 q mem
  let k := q.quotKind
  let arity : Nat := if q.part = .lift then 2 else 1
  let cv := inputValue (inputNames ds) (QuotientPackage.memberName q.part) arity
    (QuotientPackage.template q.eqIndex q.former q.ctor q.part)
  have output' : c = ConLeche.quotAt k cv := List.mem_singleton.mp output
  subst output'
  -- the stored record
  simp only [ConLeche.quotPinHit,Bool.and_eq_true,beq_iff_eq] at hh
  obtain ⟨⟨ndb,len⟩,_⟩ := hh
  have nd : ci.toConstantVal.levelParams.Nodup := ConLeche.nodup_of_nameNodup ndb
  have name : ci.name = n.constant q.index := ConLeche.Model.find?_name hit
  have stored : ConLeche.ModelOf s.model.normalize.M ci := by
    have bridge := ConLeche.isModel_of_envModelS_eqReads (R := (· = ci)) s.model.normalize
      (ConLeche.eqReads_of_offBase _ s.model.normalize_offBase) (by
        rintro c rfl
        refine ⟨c, name ▸ hit, ConLeche.StoredAs.refl c, fun _ _ _ _ _ _ => Or.inr ⟨k,_,reads⟩⟩)
    exact bridge ci rfl
  -- the declared record is the stored one, renamed
  have pinned : PinnedNames ds n := s.interprets.1
  have fixed {key : ConLeche.Name} (prot : key ∈ Reserved.protectedNames) :
      internalName ds n key = key := internalNameProtected h n unprotected pinned prot
  have lenp : (universeNames arity).length = (ConLeche.quotPin k).toConstantVal.levelParams.length :=
    (universeNames_length _).trans (quotientArity q)
  have lenq : (universeNames arity).length = ci.toConstantVal.levelParams.length := lenp.trans len.symm
  have renamed : renameConstantInfo (internalName ds n)
      (renameParams (universeNames arity) ci.toConstantVal.levelParams) (ConLeche.quotAt k cv) = ci := by
    unfold ConLeche.quotAt
    change renameConstantInfo _ _ ((ConLeche.quotPin k).atLps (universeNames arity)) = ci
    rw [renameQuotPin _ _ (fixed (by decide)) (fixed (by decide)) (fixed (by decide)) (fixed (by decide))
      (fixed (by decide)) (fixed (by decide)) k _ lenp]
    change (ConLeche.quotPin k).atLps
      ((universeNames arity).map (renameParams (universeNames arity) ci.toConstantVal.levelParams)) = ci
    rw [renameParams_map (universeNames_nodup _) lenq]
    exact reads.symm
  have moved : ConLeche.ModelOf s.model.normalize.M (renameConstantInfo (internalName ds n)
      (renameParams (universeNames arity) ci.toConstantVal.levelParams) (ConLeche.quotAt k cv)) := by
    rw [renamed]; exact stored
  refine (modelOf_rename (renameParams (universeNames arity) ci.toConstantVal.levelParams)
    (fixed (by decide)) (pinnedLiterals h n unprotected pinned) (readsAs_comp (internalName ds n) s.model.normalize.M)
    (ConLeche.quotAt k cv) (quotPin_levelsDefined k _ lenp) ?_).mp moved
  have params : (ConLeche.quotAt k cv).toConstantVal.levelParams = universeNames arity := by
    unfold ConLeche.quotAt; rw [ConLeche.Verify.atLps_cv]; rfl
  intro p hp p' hp' same
  rw [params] at hp hp'
  exact renameParams_injective (universeNames_nodup _) nd lenq hp hp' same

end VLean.TermAdmission
