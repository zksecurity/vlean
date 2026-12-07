import Proof.Families.DirectPublicReads
import Proof.Families.SingleEntries
import Proof.TermAdmission.PublicFamilyModel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- A stored recursor that is the family's `recursorInfo`, and whose rules read through the
checker's `ruleReadsB`, gives the semantic readings of the public model at any model of the
environment. -/
theorem familyIotaReads_of_recReads {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (n : Names) (b : Block)
    (stored : ∀ member ∈ b.members,
      E.find? (n.constant member.recursor.index) = some (recursorInfo b member n))
    (reads : ∀ member ∈ b.members, ConLeche.RecReads E.find? (recursorInfo b member n)) :
    FamilyIotaReads m n b := by
  intro member hmem cv k pre major rules hfind i rl hrl
  have same : recursorInfo b member n = .recInfo cv major pre k rules :=
    Option.some.inj ((stored member hmem).symm.trans hfind)
  exact PublicIotaBridge.iotaRead_of_ruleReadsB m (reads member hmem cv major pre k rules same i rl hrl)

/-- A direct family's stored recursor and constructors read at any model of the environment. -/
theorem DirectMember.iotaReads {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    {roles ann before b member} (family : DirectMember roles ann before b member)
    (m : EnvModel V E) (n : Names)
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (recursor : E.find? (n.constant member.recursor.index) = some (recursorInfo b member n)) :
    FamilyIotaReads m n b := by
  refine familyIotaReads_of_recReads m n b ?_ ?_
  · intro x hx
    obtain rfl := List.mem_singleton.mp (family.single ▸ hx)
    exact recursor
  · intro x hx
    obtain rfl := List.mem_singleton.mp (family.single ▸ hx)
    refine family.recReads n E.find? fun c hc => ?_
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
    exact constructor ⟨j,hj⟩

/-- A direct recursive family's stored recursor and constructors read at any model of the
environment. -/
theorem DirectRecursiveMember.iotaReads {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    {roles ann before b member} (family : DirectRecursiveMember roles ann before b member)
    (m : EnvModel V E) (n : Names)
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (recursor : E.find? (n.constant member.recursor.index) = some (recursorInfo b member n)) :
    FamilyIotaReads m n b := by
  refine familyIotaReads_of_recReads m n b ?_ ?_
  · intro x hx
    obtain rfl := List.mem_singleton.mp (family.single ▸ hx)
    exact recursor
  · intro x hx
    obtain rfl := List.mem_singleton.mp (family.single ▸ hx)
    refine family.recReads n E.find? fun c hc => ?_
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
    exact constructor ⟨j,hj⟩

/-- An empty family's recursor has no rules, so nothing is read. -/
theorem familyIotaReads_of_empty {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (n : Names) {b : Block} {member : Member}
    (single : b.members = [member]) (noConstructors : member.ctors = [])
    (stores : StoresFamily n E b) : FamilyIotaReads m n b := by
  intro x hx cv k pre major rules hfind i rl hrl
  obtain rfl := List.mem_singleton.mp (single ▸ hx)
  obtain ⟨ci,hit,_,_,_,_,shape⟩ := stores _ (recEntry single)
  rw [hit] at hfind
  obtain rfl := Option.some.inj hfind
  obtain ⟨m',atM,-,-,-,rs⟩ := shape
  rw [single] at atM
  obtain rfl : m' = _ := (Option.some.inj atM).symm
  simp [noConstructors] at rs
  simp [rs] at hrl

end VLean.Core.Families
