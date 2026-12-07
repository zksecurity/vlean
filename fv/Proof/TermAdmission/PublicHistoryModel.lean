import Proof.TermAdmission.PublicFamilyModel
import Proof.TermAdmission.HistoryInduction
import Proof.TermAdmission.PublicIotaExtension
import Proof.TermAdmission.PublicQuotientModel
import Proof.TermAdmission.PublicStandardRealizers

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness PublicRename
open ConLeche.SetTheory ConLeche.Model ConLeche.Sem

/-- All public records of a modeled history hold in the renamed, normalized
model once the family's semantic equation readings have been supplied. -/
theorem HistoryModel.toPublic (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ)
    (noNested : NoNested ds)
    (read : ∀ b, Declaration.family b ∈ ds → FamilyIotaReads s.model.normalize n b) :
    ConLeche.IsModel V (publicValuation V ds n s.model.normalize.M)
      (· ∈ ConLeche.constantsOf (translate ds)) := by
  intro ci record
  obtain ⟨d,out,contains⟩ := List.mem_flatMap.mp record
  obtain ⟨src,mem,rfl⟩ := List.mem_map.mp out
  have seen := List.mem_reverse.mp mem
  cases src with
  | point p => exact s.modelOfPublicPoint V h noNested.unprotected seen contains
  | quotient q => exact s.modelOfPublicQuotient V h noNested.unprotected seen contains
  | family b => exact s.modelOfPublicFamily V h noNested.unprotected seen (read _ seen) contains
  | nested p => exact (noNested p seen).elim

/-- The public renaming fixes the equality name, so equality has the same
denotation on typed arguments as in the normalized environment model. -/
theorem HistoryModel.publicEqDenotation (V : Type _) [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) (h : Admits ds Γ) (unprotected : NestedUnprotected ds) :
    PublicStandard.EqDenotation (publicValuation V ds n s.model.normalize.M) := by
  have fixed : internalName ds n ConLeche.eqName = ConLeche.eqName :=
    internalNameProtected h n unprotected s.interprets.1 (by decide)
  intro k T L R hT hL hR
  unfold publicValuation
  rw [fixed]
  exact ConLeche.eqReads_of_offBase s.model.normalize s.model.normalize_offBase k T L R hT hL hR

/-- Reading an already modeled family's equations is stable as later
declarations extend the environment and preserve its interpretation. -/
theorem FamilyIotaReads.extend {V : Type _} [ConLeche.SetTheory V]
    {E F : ConLeche.Env} {m : EnvModel V E} {m' : EnvModel V F} {n : Names} {b : Block}
    (read : FamilyIotaReads m n b) (stored : StoresFamily n E b)
    (keep : Keeps E F) (agree : AgreeOn E m.M m'.M) :
    FamilyIotaReads m' n b := by
  intro member hm cv k pre major rules found i rule active
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hm
  let e : Entry := ⟨member.recursor,.recursor j,b.numUniverses + b.large.toNat⟩
  have he : e ∈ b.entries := List.mem_append_right _ (List.mem_map.mpr
    ⟨(member,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩)
  obtain ⟨old,atOld,_⟩ := stored e he
  have hit := keep _ _ atOld
  have oldEq := Option.some.inj (hit.symm.trans found)
  subst old
  exact PublicIotaBridge.IotaRead.extend
    (read member hm _ _ _ _ _ atOld i rule active) keep agree m.wf atOld (List.mem_of_getElem? active)

theorem FamilyIotaReads.extendNormalized {V : Type _} [ConLeche.SetTheory V]
    {E F : ConLeche.Env} {m : EnvModel V E} {m' : EnvModel V F} {n : Names} {b : Block}
    (read : FamilyIotaReads m.normalize n b) (stored : StoresFamily n E b)
    (keep : Keeps E F) (agree : AgreeOn E m.M m'.M) :
    FamilyIotaReads m'.normalize n b := by
  apply read.extend stored keep
  intro key present
  obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp present
  have next := Option.isSome_iff_exists.mpr ⟨ci,keep _ _ loc⟩
  exact (m.normalize_agree key present).symm.trans
    ((agree key present).trans (m'.normalize_agree key next))

/-- The exact record read by the syntactic reader gives a semantic reading
at the stored model. Useful for the direct arms and preinstalled basis. -/
theorem FamilyIotaReads.ofSingle {V : Type _} [ConLeche.SetTheory V]
    {E : ConLeche.Env} (m : EnvModel V E) {n : Names} {b : Block} {member : Member}
    (single : b.members = [member]) {rec : ConLeche.ConstantInfo}
    (stored : E.find? (n.constant member.recursor.index) = some rec)
    (reads : ConLeche.RecReads E.find? rec) : FamilyIotaReads m n b := by
  intro member' hm cv k pre major rules found i rule active
  rw [single,List.mem_singleton] at hm
  subst member'
  exact PublicIotaBridge.iotaRead_of_ruleReadsB m
    (reads _ _ _ _ _ (Option.some.inj (stored.symm.trans found)) _ _ active)

/-- The extra invariant needed by the public interpretation of a prefix. -/
def HistoryModel.Ready {V : Type _} [ConLeche.SetTheory V] {ds Γ n a base}
    (s : HistoryModel V ds Γ n a base) : Prop :=
  ∀ b, Declaration.family b ∈ ds → FamilyIotaReads s.model.normalize n b

/-- Extending a prefix carries all old readings. Only the newly installed
block, if there is one, needs to supply a reading. -/
theorem HistoryModel.Ready.cons {V : Type _} [ConLeche.SetTheory V] {ds Γ n a a' base}
    {s : HistoryModel V ds Γ n a base} (ready : s.Ready)
    {d : Declaration} {after : Context} {s' : HistoryModel V (d::ds) after n a' base}
    (keep : Keeps s.env s'.env) (agree : AgreeOn s.env s.model.M s'.model.M)
    (current : ∀ b, Declaration.family b = d → FamilyIotaReads s'.model.normalize n b) : s'.Ready := by
  intro b mem
  rcases List.mem_cons.mp mem with now | prior
  · exact current b now
  · exact (ready b prior).extendNormalized (s.interprets.2.2.1 b prior) keep agree

end VLean.TermAdmission
