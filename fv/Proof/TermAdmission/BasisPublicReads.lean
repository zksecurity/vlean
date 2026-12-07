import Proof.TermAdmission.SmallBasis
import Proof.TermAdmission.PublicHistoryModel
import Proof.Families.DirectPublicReads

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Families CoreSoundness
open ConLeche ConLeche.SetTheory ConLeche.Model

private theorem boolRecReads (find? : Name → Option ConstantInfo)
    (low : find? boolFalseName = some (boolCtor false))
    (high : find? boolTrueName = some (boolCtor true)) :
    RecReads find? boolRec := by
  unfold boolRec recursorInfo
  apply recReads_of_rules
  intro i r atRule
  rcases i with _ | _ | i
  · have one := Option.some.inj atRule
    subst r
    exact ruleReadsB_of_firstReads (cvj := (boolCtor false).toConstantVal) low (by decide +kernel)
  · have two := Option.some.inj atRule
    subst r
    exact ruleReadsB_of_firstReads (cvj := (boolCtor true).toConstantVal) high (by decide +kernel)
  · have impossible : none = some r := atRule
    contradiction

private theorem listRecReads (find? : Name → Option ConstantInfo)
    (nil : find? listNilName = some (listCtor Example.ListFamily.nilCtor))
    (cons : find? listConsName = some (listCtor Example.ListFamily.consCtor)) :
    RecReads find? listRec := by
  unfold listRec recursorInfo
  apply recReads_of_rules
  intro i r atRule
  rcases i with _ | _ | i
  · have eq := Option.some.inj atRule
    subst r
    exact ruleReadsB_of_firstReads (cvj := (listCtor Example.ListFamily.nilCtor).toConstantVal)
      nil (by decide +kernel)
  · have eq := Option.some.inj atRule
    subst r
    exact ruleReadsB_of_firstReads (cvj := (listCtor Example.ListFamily.consCtor).toConstantVal)
      cons (by decide +kernel)
  · have impossible : none = some r := atRule
    contradiction

/-- Each recursor preinstalled in the small basis reads in an environment
that preserves the basis lookups. -/
theorem basisRecReads {E : Env} (keeps : Keeps env E) (rec : ConstantInfo)
    (basis : rec = eqRecA.atLps (motiveFormal :: familyFormals 1) ∨
      rec = boolRec ∨ rec = natRecA.atLps [motiveFormal] ∨ rec = listRec) :
    RecReads E.find? rec := by
  rcases basis with rfl | rfl | rfl | rfl
  · exact eqRecAt_reads E.find? (keeps _ _ rfl)
  · exact boolRecReads E.find? (keeps _ _ rfl) (keeps _ _ rfl)
  · exact natRecAt_reads E.find? (keeps _ _ rfl) (keeps _ _ rfl)
  · exact listRecReads E.find? (keeps _ _ rfl) (keeps _ _ rfl)

/-- Once replay publishes a preinstalled family, its semantic readings
need only the recursor name and the preserved small-basis records. -/
theorem basisFamilyIotaReads {V : Type _} [SetTheory V] {E : Env} (m : EnvModel V E)
    {n : Names} {b : Block} {member : Member} (one : b.members = [member])
    (keeps : Keeps env E) (name : n.constant member.recursor.index =
      (eqName.str "rec") ∨ n.constant member.recursor.index = boolName.str "rec" ∨
      n.constant member.recursor.index = (natName.str "rec") ∨
      n.constant member.recursor.index = (listName.str "rec")) :
    FamilyIotaReads m n b := by
  rcases name with eq | bool | nat | list
  · exact FamilyIotaReads.ofSingle m one (eq.symm ▸ keeps _ _ (show env.find? (eqName.str "rec") =
      some (eqRecA.atLps (motiveFormal :: familyFormals 1)) from rfl))
      (basisRecReads keeps _ (.inl rfl))
  · exact FamilyIotaReads.ofSingle m one (bool.symm ▸ keeps _ _ (show env.find? (boolName.str "rec") =
      some boolRec from rfl)) (basisRecReads keeps _ (.inr (.inl rfl)))
  · exact FamilyIotaReads.ofSingle m one (nat.symm ▸ keeps _ _ (show env.find? (natName.str "rec") =
      some (natRecA.atLps [motiveFormal]) from rfl)) (basisRecReads keeps _ (.inr (.inr (.inl rfl))))
  · exact FamilyIotaReads.ofSingle m one (list.symm ▸ keeps _ _ (show env.find? (listName.str "rec") =
      some listRec from rfl)) (basisRecReads keeps _ (.inr (.inr (.inr rfl))))

end VLean.TermAdmission.SmallBasis
