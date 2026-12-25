import Proof.EndToEnd.Readback.Match.Block.Rows
import Proof.EndToEnd.Readback.Term
import Proof.K.RecItem.Digest

/-! The rule digests of a recursor interface.

The encoder hashes the rules in the order of the record. Each digest commits
to the field count, to the address that the scope gives the constructor and to
the right-hand side. The firing mode of a rule is not hashed. For a recursor
of one of the formers, the encoder also compares the field count with the
scope. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Swirl CoreSoundness
open K.Expressions (readDigest)
open K.Judgment (references)
open private recRuleHash from Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff preserves_recRuleHash preserves_mapM from Proof.EndToEnd.EncodingSchedule

/-- The digest of one rule, opened. `params` are the universe parameters of
the recursor and `scope` is the address table of the interface. -/
def RuleOpening (log : J0.Log) (ds : Array Digest) (scope : Addresses)
    (slot : J0.Digest → Nat) (names : Names) (params : List ConLeche.Name)
    (rule : ConLeche.RecRule) (digest : J0.Digest) : Prop :=
  ∃ (ctor : Address) (rhs : J0.Digest),
    scope.lookup rule.ctor = some ctor ∧ ctor.constructor.isSome ∧
    (ofNat rule.nfields).val = rule.nfields ∧
    K.RecItem.Opens log (ofNat rule.nfields) (digestAt ds ctor.digest) rhs digest ∧
    names.constant (slot (digestAt ds ctor.digest)) = rule.ctor ∧
    term (declarationNames names params) id (readDigest log (references log slot) rhs) = rule.rhs

/-- The scope gives the constructor of the rule the same number of fields. -/
def RuleFields (scope : Addresses) (rule : ConLeche.RecRule) : Prop :=
  ∃ ctor parent, scope.lookup rule.ctor = some ctor ∧
    ctor.constructor = some (parent, rule.nfields)

variable {log : J0.Log} {s f : Schedule} {ds : Array Digest} {i : Ref} {scope : Addresses}
    {slot : J0.Digest → Nat} {names : Names} {params : List ConLeche.Name}

theorem rule_opening {rule : ConLeche.RecRule} (good : ¬J0.Bad log)
    (named : AddressNames ds scope slot names)
    (built : (recRuleHash ⟨scope, []⟩ params rule).run s = some (i, f)) (h : Logged log ds f) :
    RuleOpening log ds scope slot names params rule (digestAt ds i) := by
  unfold recRuleHash at built
  obtain ⟨ctor, _, lookup, tail⟩ := build_bind_iff.mp built
  obtain ⟨hit, rfl⟩ := built_option lookup
  obtain ⟨_, _, isCtor, afterCtor⟩ := build_bind_iff.mp tail
  obtain ⟨made, rfl⟩ := built_option isCtor
  obtain ⟨rhs, _, body, emitted⟩ := build_bind_iff.mp afterCtor
  obtain ⟨before, small, opened⟩ := logged_scalar emitted h
  obtain ⟨_, _, read, value⟩ := read_expr good named body before
  exact ⟨ctor, digestAt ds rhs, hit, by rw [made]; rfl, small, opened, named hit,
    by rw [read.eq, value]⟩

/-- The digests of all the rules, position by position. -/
theorem rules_opening {rules : List ConLeche.RecRule} {refs : List Ref} (good : ¬J0.Bad log)
    (named : AddressNames ds scope slot names) (wf : s.WellFormed)
    (built : (rules.mapM (recRuleHash ⟨scope, []⟩ params)).run s = some (refs, f))
    (h : Logged log ds f) :
    Logged log ds s ∧
      List.Forall₂ (RuleOpening log ds scope slot names params) rules (refs.map (digestAt ds)) :=
  ⟨h.restrict wf (preserves_mapM _ (fun _ _ => preserves_recRuleHash _ _ _) wf built).2,
    mapM_logged wf (preserves_recRuleHash _ _) (fun _ => rule_opening good named) built h⟩

/-- The comparison of the field counts adds no hash. -/
theorem rules_fields {rules : List ConLeche.RecRule} {out : PUnit}
    (built : (forIn rules PUnit.unit fun rule _ => do
      let hit ← liftOption (scope.lookup rule.ctor)
      let (_, fields) ← liftOption hit.constructor
      require (rule.nfields == fields)
      pure (ForInStep.yield PUnit.unit) : Build PUnit).run s = some (out, f)) :
    f = s ∧ ∀ rule ∈ rules, RuleFields scope rule := by
  induction rules generalizing s with
  | nil =>
    rw [List.forIn_nil] at built
    exact ⟨(Prod.mk.inj (Option.some.inj built)).2.symm, by simp⟩
  | cons rule rules ih =>
    rw [List.forIn_cons] at built
    obtain ⟨step, _, first, rest⟩ := build_bind_iff.mp built
    obtain ⟨ctor, _, lookup, tail⟩ := build_bind_iff.mp first
    obtain ⟨hit, rfl⟩ := built_option lookup
    obtain ⟨⟨parent, fields⟩, _, isCtor, afterCtor⟩ := build_bind_iff.mp tail
    obtain ⟨made, rfl⟩ := built_option isCtor
    obtain ⟨_, _, check, done⟩ := build_bind_iff.mp afterCtor
    obtain ⟨same, rfl⟩ := built_require check
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    obtain ⟨rfl, all⟩ := ih rest
    refine ⟨rfl, fun r mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨ctor, parent, hit, by rw [made, beq_iff_eq.mp same]⟩
    · exact all r mem

end VLean.EndToEnd.Encoder
