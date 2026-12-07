import Proof.TermAdmission.Ownership
import Proof.TermAdmission.Semantics
import Proof.TermAdmission.QuotientModel

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open VLean.Core.Admission.QuotientPackage (template)
open ConLeche.Model ConLeche.Sem

private theorem quotientAgreements {Γ after : Families.Context} {d : QuotientEntry} {known : Nat → Option ConLeche.Name}
    (step : QuotientStep known Γ d after) {n : Names} {E : ConLeche.Env}
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (nat : Γ.1.natAddress d.index = false) (nc : Γ.1.natCtorAddress d.index = none)
    (bc : Γ.1.boolCtorAddress d.index = none)
    (member : n.constant d.index = (ConLeche.quotPin d.quotKind).name)
    {ci : ConLeche.ConstantInfo} (found : E.find? (n.constant d.index) = some ci)
    (len : ci.toConstantVal.levelParams.length = (ConLeche.quotPin d.quotKind).toConstantVal.levelParams.length)
    (distinct : ci.toConstantVal.levelParams.Nodup)
    (ty : ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id
      (template d.eqIndex d.former d.ctor d.part)) :
    CoreSoundness.Agreements after.1 after.2 n E := by
  rcases step with ⟨untyped,_⟩
  rcases d with ⟨i,k,e,q,ctor⟩
  cases k <;> apply publishAgreements old owners untyped nat nc bc <;> constructor
  all_goals solve
    | exact ⟨_,found,len,distinct,ty⟩
    | intro v h; cases h
    | intro h; exact (Nat.not_lt_zero _ h).elim
    | intro tag eq; cases eq; exact member

theorem extendQuotient {V : Type _} [ConLeche.SetTheory V] {Γ after : Families.Context}
    {d : QuotientEntry} {known : Nat → Option ConLeche.Name}
    (step : QuotientStep known Γ d after) {n : Names}
    (names : ∀ i name, known i = some name →
      name ∈ [ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName] → n.constant i = name)
    (member : n.constant d.index = (ConLeche.quotPin d.quotKind).name)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ) (fresh : E.find? (ConLeche.quotPin d.quotKind).name = none)
    (nat : Γ.1.natAddress d.index = false) (nc : Γ.1.natCtorAddress d.index = none)
    (bc : Γ.1.boolCtorAddress d.index = none) (cover : LfpCover m []) :
    let ci := ConLeche.quotPin d.quotKind
    ∃ m' : EnvModel V (E.consC ci), AgreeOn E m.M m'.M ∧ m'.lfpBlocks = m.lfpBlocks ∧
      LfpCover m' [] ∧ m'.M ci.name = quotLeafK V d.quotKind ∧
      CoreSoundness.Agreements after.1 after.2 n (E.consC ci) ∧ OwnersTyped after := by
  let ci := ConLeche.quotPin d.quotKind
  have levelAg : EnvironmentAgreement Γ.1 (declarationNames n ci.toConstantVal.levelParams) E :=
    ⟨ag.environment.primitiveLookup,ag.environment.boolCtorLookup,ag.environment.natCtorLookup,
     ag.environment.stringLookup,ag.environment.stringHead,ag.environment.natLookup,
     ag.environment.typeLookup,ag.environment.definitionLookup⟩
  obtain ⟨m',agree,blocks,cov,val,ty⟩ := installQuotient step n names m levelAg fresh cover
  have old := transportCons ag owners fresh
  have found : (E.consC ci).find? (n.constant d.index) = some ci := member ▸ E.find?_cons_self ci
  have distinct : (ConLeche.quotPin d.quotKind).toConstantVal.levelParams.Nodup := by
    rcases d with ⟨_,k,_,_,_⟩; cases k <;> dsimp only [QuotientEntry.quotKind] <;> decide
  refine ⟨m',agree,blocks,cov,val,quotientAgreements step old owners nat nc bc member found rfl distinct ty,?_⟩
  cases step; cases d with | mk i k e q ctor => cases k <;> apply publishOwners owners

/-- Specialise the installer to a reachable prefix. Earlier admission already
accounts for the family publications and rules out unowned literal pins. -/
theorem extendAdmittedQuotient {V : Type _} [ConLeche.SetTheory V] {Γ after : Families.Context}
    {xs a d} (earlier : Admits xs Γ) (step : QuotientStep (canonical xs) Γ d after)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E)
    (interp : Interprets V xs n E m a) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (member : n.constant d.index = (ConLeche.quotPin d.quotKind).name)
    (fresh : E.find? (n.constant d.index) = none) (cover : LfpCover m []) :
    let ci := ConLeche.quotPin d.quotKind
    ∃ m' : EnvModel V (E.consC ci), AgreeOn E m.M m'.M ∧ m'.lfpBlocks = m.lfpBlocks ∧
      LfpCover m' [] ∧ m'.M ci.name = quotLeafK V d.quotKind ∧
      CoreSoundness.Agreements after.1 after.2 n (E.consC ci) ∧ OwnersTyped after := by
  have scopes := owned earlier
  have vacant : Fresh Γ d.index := by cases step; assumption
  obtain ⟨nat,nc,bc⟩ := scopes.2 _ vacant
  refine extendQuotient step (fun i name hit h => interp.1 i name hit ?_) member m ag
    scopes.1 (member ▸ fresh) nat nc bc cover
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

/-- Reusing a quotient member from the auxiliary environment adds only its
new source facts. The stored quotient interpretation and fixed-point records
continue to come from the very same model. -/
theorem reuseAdmittedQuotient {V : Type _} [ConLeche.SetTheory V] {Γ after : Families.Context}
    {xs a d} (earlier : Admits xs Γ) (step : QuotientStep (canonical xs) Γ d after)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E)
    (interp : Interprets V xs n E m a) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (member : n.constant d.index = (ConLeche.quotPin d.quotKind).name)
    {ci : ConLeche.ConstantInfo} (found : E.find? (n.constant d.index) = some ci) :
    CoreSoundness.Agreements after.1 after.2 n E ∧
    ConLeche.quotPinHit d.quotKind ci.toConstantVal = true ∧ ci = ConLeche.quotAt d.quotKind ci.toConstantVal := by
  have scopes := owned earlier
  have vacant : Fresh Γ d.index := by cases step; assumption
  obtain ⟨nat,nc,bc⟩ := scopes.2 _ vacant
  have pinned : ConLeche.reservedBasisNames.contains (ConLeche.quotPin d.quotKind).name = true := by
    rcases d with ⟨_,k,_,_,_⟩; cases k <;> dsimp only [QuotientEntry.quotKind] <;> decide
  have info : ConLeche.pinnedInfo (ConLeche.quotPin d.quotKind).name = ConLeche.quotPin d.quotKind := by
    rcases d with ⟨_,k,_,_,_⟩; cases k <;> rfl
  have copy := (m.laws.basis_pinned _ ci (member ▸ found) pinned).1
  rw [info] at copy
  obtain ⟨eq,distinct,len⟩ := copy
  have cv := congrArg ConLeche.ConstantInfo.toConstantVal eq
  rw [ConLeche.Verify.atLps_cv] at cv
  have nodup {ps : List ConLeche.Name} (nd : ps.Nodup) : ConLeche.Name.nodup ps = true := by
    induction ps with
    | nil => rfl
    | cons x xs ih => simp [ConLeche.Name.nodup,(List.nodup_cons.mp nd).1,ih (List.nodup_cons.mp nd).2]
  refine ⟨quotientAgreements step ag scopes.1 nat nc bc member found len distinct ?_,?_,eq⟩
  · have ty := quotientTypeAt step n (fun i name hit h => interp.1 i name hit (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> decide)) ci.toConstantVal.levelParams len
    exact (congrArg ConLeche.ConstantVal.type cv).trans ty.symm
  · simp only [ConLeche.quotPinHit,Bool.and_eq_true,beq_iff_eq]
    refine ⟨⟨nodup distinct,len⟩,?_⟩
    exact (show ∀ x y : ConLeche.ConstantVal, x = y → x.beqP y = true by
      rintro x _ rfl; simp [ConLeche.ConstantVal.beqP]) _ _ cv

end VLean.TermAdmission
