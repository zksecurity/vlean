import Proof.TermAdmission.Publication
import Proof.TermAdmission.QuotientModel

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open VLean.AdmissionSoundness.QuotientPackage (template)
open ConLeche.Model ConLeche.Sem

theorem extendQuotient {V : Type _} [ConLeche.SetTheory V] {Γ after : Families.Context}
    {d : QuotientEntry} {known : Nat → Option ConLeche.Name}
    (step : QuotientStep known Γ d after) {n : Names}
    (names : ∀ i name, known i = some name →
      name ∈ [ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName] → n.constant i = name)
    (member : n.constant d.index = (ConLeche.quotPin d.quotKind).name)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : Recursive.Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ) (fresh : E.find? (ConLeche.quotPin d.quotKind).name = none)
    (nat : Γ.1.natAddress d.index = false) (nc : Γ.1.natCtorAddress d.index = none)
    (bc : Γ.1.boolCtorAddress d.index = none) (cover : LfpCover m []) :
    let ci := ConLeche.quotPin d.quotKind
    ∃ m' : EnvModel V (E.consC ci), AgreeOn E m.M m'.M ∧ m'.lfpBlocks = m.lfpBlocks ∧
      LfpCover m' [] ∧ m'.M ci.name = quotLeafK V d.quotKind ∧
      Recursive.Agreements after.1 after.2 n (E.consC ci) ∧ OwnersTyped after := by
  let ci := ConLeche.quotPin d.quotKind
  have levelAg : EnvironmentAgreement Γ.1 (declarationNames n ci.toConstantVal.levelParams) E :=
    ⟨ag.environment.primitiveLookup,ag.environment.boolCtorLookup,ag.environment.natCtorLookup,
     ag.environment.stringLookup,ag.environment.stringHead,ag.environment.natLookup,
     ag.environment.typeLookup,ag.environment.definitionLookup⟩
  obtain ⟨m',agree,blocks,cov,val,ty⟩ := installQuotient step n names m levelAg fresh cover
  have old := transportCons ag owners fresh
  have found : (E.consC ci).find? (n.constant d.index) = some ci := member ▸ E.find?_cons_self ci
  have distinct : ci.toConstantVal.levelParams.Nodup := by
    rcases d with ⟨i,k,e,q,ctor⟩; cases k <;> dsimp only [ci,QuotientEntry.quotKind] <;> decide
  rcases step with ⟨untyped,_⟩
  refine ⟨m',agree,blocks,cov,val,?_,?_⟩
  · rcases d with ⟨i,k,e,q,ctor⟩
    cases k <;> apply publishAgreements old owners untyped nat nc bc <;> constructor
    all_goals solve
      | exact ⟨_,found,rfl,distinct,ty⟩
      | intro v h; cases h
      | intro h; exact (Nat.not_lt_zero _ h).elim
      | intro tag eq; cases eq; exact member
  · cases d with | mk i k e q ctor => cases k <;> apply publishOwners owners

end VLean.TermAdmission
