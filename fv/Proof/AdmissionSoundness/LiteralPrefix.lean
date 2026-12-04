import Spec.CoreSoundness.Model

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

-- The raw Address and ConstType reads for Nat suffice for the circuit's
-- literal rule. Agreement additionally demands both constructors in the
-- target, even on a prefix which has so far published only the former.
theorem natPrefixNeedsConstructors {src : Environment} {n : Names} {E : ConLeche.Env}
    (ag : EnvironmentAgreement src n E) {c q : Nat} {t : Expr}
    (addr : src.natAddress c = true) (typed : src.constType c 0 t q) :
    (E.find? ConLeche.natZeroName).isSome ∧ (E.find? ConLeche.natSuccName).isSome := by
  have installed := (ag.natLookup c q t addr typed).2
  simp only [ConLeche.natLitStored,Bool.and_eq_true] at installed
  exact ⟨installed.1.2,installed.2⟩

-- String.ofList itself is a later point declaration referring to String.
-- Literal typing in rule.rs:1084–1091 requests just the String Address and
-- ConstType. Complete agreement already demands String.ofList at that point.
theorem stringPrefixNeedsOfList {src : Environment} {n : Names} {E : ConLeche.Env}
    (ag : EnvironmentAgreement src n E) {c q : Nat} {t : Expr}
    (addr : src.stringAddress c = some .stringType) (typed : src.constType c 0 t q) :
    (E.find? ConLeche.stringOfListName).isSome := by
  have installed := (ag.stringLookup c q t addr typed).2
  simp only [ConLeche.strLitStored,Bool.and_eq_true] at installed
  exact installed.1.1.1.1.1.2

-- In particular, the hypothesis at the point which would install ofList
-- conflicts with the ordinary freshness condition for that very step.
theorem stringInstallerPrefix {src : Environment} {n : Names} {E : ConLeche.Env}
    {c q : Nat} {t : Expr} (addr : src.stringAddress c = some .stringType)
    (typed : src.constType c 0 t q) (fresh : E.find? ConLeche.stringOfListName = none) :
    ¬EnvironmentAgreement src n E := by
  intro ag
  have h := stringPrefixNeedsOfList ag addr typed
  rw [fresh] at h
  exact nomatch h

end VLean.AdmissionSoundness
