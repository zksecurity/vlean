import Proof.Families.NestedRelaxedLeaves
import Proof.Families.NestedRelaxedMetadata
import Proof.Families.NestedPublicIota

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRelaxedFinishBridge
open ConLeche VLean.Core.Families.Nested VLean.TermAdmission.PublicRename
open VLean.CoreSoundness
open VLean.FamilySoundness.NestedPublicResolution VLean.FamilySoundness.NestedPublicIota
open VLean.FamilySoundness.NestedFinishRename VLean.FamilySoundness.NestedLiteralFinish
open VLean.FamilySoundness.NestedLiteralRename VLean.FamilySoundness.NestedGeneratorRename
open VLean.FamilySoundness.NestedPublicRowsRename
open VLean.FamilySoundness.NestedLiteralPass VLean.FamilySoundness.NestedLiteralBlock

theorem consBlockInds_tables (p : BlockShape) (isRec : Bool) :
    ∀ (cs : List ConstantVal) (i : Nat) (env : Env),
      (consBlockInds p isRec cs i env).tables = env.tables
  | [], _, _ => rfl
  | _ :: cs, i, _env => consBlockInds_tables p isRec cs (i + 1) _

theorem consSumCtors_tables (np : Nat) (T : Name) :
    ∀ (cs : List (ConstantVal × Nat)) (env : Env), (consSumCtors np T cs env).tables = env.tables
  | [], _ => rfl
  | _ :: cs, _env => consSumCtors_tables np T cs _

theorem consBlockCtors_tables (np : Nat) :
    ∀ (groups : List (Name × List (ConstantVal × Nat))) (env : Env),
      (consBlockCtors np groups env).tables = env.tables
  | [], _ => rfl
  | (T, cs) :: groups, env => by
    rw [consBlockCtors, consBlockCtors_tables, consSumCtors_tables]

theorem ctorEnv_tables (env : Env) (p : BlockShape) (sort : ConLeche.Level) :
    (ctorEnv env p sort).tables = env.tables := by
  rw [ctorEnv, consBlockCtors_tables, formerEnv, consBlockInds_tables]

/-- A staged push cannot activate an old projection table under a fresh name. -/
theorem tableFresh_of_vacant {old target : Env} (wf : EnvWF old)
    (tables : target.tables = old.tables) {name : Name} (vacant : old.find? name = none) :
    target.findTable? name = none := by
  cases h : target.findTable? name with
  | none => rfl
  | some t =>
    obtain ⟨mem, eq, _⟩ := Env.findTable?_mem h
    rw [tables] at mem
    have stored := (wf.tables t mem).1
    rw [eq, vacant] at stored
    contradiction

theorem blockRulePartsAt_rename {ann : Nat → Option Nat} {r : Name → Name}
    {find find' : Name → Option ConstantInfo} (roles : AnnotationRoles ann r find')
    (ctors : ∀ c cv np nf parent, find c = some (.ctorInfo cv np nf parent) →
      find' (r c) = some (.ctorInfo (renameConstantVal r id cv) np nf (r parent)))
    (p : BlockShape)
    (parts : ∀ rc ∈ p.recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
      PublicCheck.RulePartsAt ann find rc.cvR rc.mI rc.rP i {rl with fire := recFire p rc}) :
    ∀ rc ∈ (renameBlockShape r p).recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
      RulePartsLiteral find' rc.cvR rc.mI rc.rP i
        {rl with fire := recFire (renameBlockShape r p) rc} := by
  intro rc mem i rule atRule
  obtain ⟨rc0, mem0, rfl⟩ := List.mem_map.mp mem
  change (rc0.rules.map (renameRecRule r id))[i]? = some rule at atRule
  rw [List.getElem?_map, Option.map_eq_some_iff] at atRule
  obtain ⟨rule0, atRule0, rfl⟩ := atRule
  have hr := rulePartsAt_rename roles ctors (parts rc0 mem0 i rule0 atRule0)
  have eq : ({renameRecRule r id rule0 with
      fire := recFire (renameBlockShape r p) (renameRecShape r rc0)} : RecRule) =
      renameRecRule r id {rule0 with fire := recFire p rc0} := by
    rw [recFire_rename]; rfl
  rw [eq]
  exact hr

theorem relaxed_projections {V : Type _} [ConLeche.SetTheory V]
    {before : VLean.Core.Families.Context} {groups : List SourceGroup} {p : PublicBlock}
    {roles : VLean.Core.Families.Roles} {ann : Nat → Option Nat}
    {src : PublicCheck.Sources before groups} {w : PublicCheck.RelaxedWitness}
    {after : VLean.Core.Families.Context}
    (cert : PublicCheck.RelaxedCertificate roles ann groups before p src w after)
    {old target : Env} {n : Names} {r : Name → Name}
    (model : ConLeche.Model.EnvModel V old) (agree : EnvironmentAgreement before.1 n old)
    (keep : ∀ c ci, old.find? c = some ci → target.find? c = some ci)
    (types : InstRenamedLookups r (PublicCheck.ctorView src p) target)
    (wf : EnvWF old) (tables : target.tables = old.tables)
    (vacant : ∀ m ∈ (PublicCheck.shape p w.sort).members, old.find? (r m.declared.name) = none) :
    blockTables (renameBlockShape r (PublicCheck.shape p w.sort))
        (renameBlockShape r (PublicCheck.shape p w.sort)).members =
      some (w.tables.map (renameTable r)) ∧
    ∀ t ∈ w.tables.map (renameTable r), ProjectionLiteral target t := by
  constructor
  · have hb := blockTables_rename r (PublicCheck.shape p w.sort) (PublicCheck.shape p w.sort).members
    rw [cert.tables] at hb
    exact hb
  · intro t mem
    obtain ⟨t0, mem0, rfl⟩ := List.mem_map.mp mem
    obtain ⟨ms, hms, name⟩ := blockTables_names _ _ _ cert.tables t0 mem0
    have fresh : target.findTable? (r t0.structName) = none := by
      rw [name]
      exact tableFresh_of_vacant wf tables (vacant ms hms)
    exact projectionAt_renamed model agree keep types fresh (cert.projections t0 mem0)

end VLean.FamilySoundness.NestedRelaxedFinishBridge
