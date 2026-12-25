import Proof.EndToEnd.Readback.Match.Recursor.Support
import Proof.K.History.Evidence.Retention
import Proof.TermAdmission.PublicFamilyModel
import Proof.TermAdmission.PublicNestedModel

/-! What a kept history states about one of its recursors.

`RecursorSource` collects the record in the translated history and the facts that
the invariant retains for its address. An ordinary family is the public block
without auxiliaries, so one form covers its recursors, the recursors of a nested
block and the auxiliary recursors. The slot and the rules may come from different
batches. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Match
open Core Core.Admission Core.Families TermAdmission CoreSoundness
open Core.Families.Nested (PublicBlock RuleRecord RecursorRecord)
open K.History (Assignment Batch Admitted Retains RuleTable CountAt RecAt HasRules)
open K.History.Reuse (Stored)
open Support (Declares RecordRefs)
open private recEntry ctorEntry familyBounds from Proof.TermAdmission.PublicFamilyModel
open private nestedBounds from Proof.TermAdmission.PublicNestedModel

/-- A rule of the public stream, for a recursor with `u` universes. -/
def sourceRule (names : Names) (u : Nat) (item : RuleRecord) : ConLeche.RecRule :=
  { ctor := names.constant item.ctor, nfields := item.numFields, fire := .plain,
    rhs := term (declarationNames names (universeNames u)) id item.rhs }

/-- The public record of a recursor. -/
def sourceRecursor (names : Names) (r : RecursorRecord) (u pre : Nat) (k : Bool) :
    ConLeche.ConstantInfo :=
  .recInfo (inputValue names r.constant.name u r.constant.type) (pre + r.numIndices) pre k
    (r.rules.map (sourceRule names u))

/-- The recursor `r` of the history `ds`, with `u` universes, `np` parameters, the
prefix `pre` and the K flag `k`. -/
structure RecursorSource (key : Swirl.OracleCircuit) (params : Array Swirl.F) (log : J0.Log)
    (ids : Assignment) (ds : List Declaration) (r : RecursorRecord) (u np pre : Nat)
    (k : Bool) : Prop where
  record : sourceRecursor (inputNames ds) r u pre k ∈ ConLeche.constantsOf (translate ds)
  declared : (r.constant.index, r.constant.name) ∈ historyEntries ds
  stored : ∃ b : Batch key params log, Stored b ids r.constant.index u r.constant.type
  table : ∃ b : Batch key params log, RuleTable b ids r.constant.index r.rules
  count : CountAt ids log r.constant.index u
  fields : RecAt ids log r.constant.index np pre r.numIndices k
  typeLevels : exprLpb r.constant.type ≤ u
  rhsLevels : ∀ item ∈ r.rules, exprLpb item.rhs ≤ u
  refs : RecordRefs (Declares ds) r
  ctors : ∀ item ∈ r.rules, Declares ds item.ctor

variable {key : Swirl.OracleCircuit} {params : Array Swirl.F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context}

/-- The public record of the recursor of a member. -/
def memberRecursor (m : Member) : RecursorRecord :=
  ⟨m.recursor, m.numIndices, m.ctors.map fun c => ⟨c.index, c.numFields, c.rhs⟩⟩

theorem ordinary_recursors {B : Families.Block} {r : RecursorRecord}
    (mem : r ∈ (PublicBlock.mk B []).recursors) : ∃ m ∈ B.members, r = memberRecursor m := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_right (by simp))
  exact ⟨m, hm, rfl⟩

private theorem recursor_entry {B : Families.Block} {m : Member} (mem : m ∈ B.members) :
    ∃ e ∈ B.entries, e.constant = m.recursor ∧
      e.universes = B.numUniverses + B.large.toNat := by
  obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨_, recEntry hit, rfl, rfl⟩

theorem family_source (ok : Admitted ids log ds Γ) (retain : Retains key params ids log)
    {B : Families.Block} (mem : Declaration.family B ∈ ds) {m : Member} (hm : m ∈ B.members) :
    RecursorSource key params log ids ds (memberRecursor m) (B.numUniverses + B.large.toNat)
      B.numParams B.recPrefix m.isK := by
  obtain ⟨e, he, constant, universes⟩ := recursor_entry hm
  obtain ⟨bounds, rhsBounds⟩ := familyBounds ok.reaches mem
  obtain ⟨b, placed⟩ := ok.placements retain _ mem
  obtain ⟨b', rules⟩ := ok.rules retain _ mem
  have refs := Support.family_supported ok.reaches mem m hm
  have label {c : Constructor} (hc : c ∈ m.ctors) : (inputNames ds).constant c.index = c.name := by
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp hc
    exact inputNameAt ok.reaches (List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr
      ⟨_, ctorEntry hit at_, rfl⟩⟩)
  refine ⟨?_, ?_, ⟨b, ?_⟩, ⟨b', rules m hm⟩, ?_, (ok.fields retain).ordinary mem |>.recursor m hm,
    ?_, ?_, ⟨refs.type, ?_⟩, ?_⟩
  · refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨.family B, List.mem_reverse.mpr mem, rfl⟩, ?_⟩
    refine List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, ?_⟩)
    unfold sourceRecursor memberRecursor
    refine congrArg (ConLeche.ConstantInfo.recInfo _ _ _ _) ?_
    rw [List.map_map]
    refine List.map_congr_left fun c hc => ?_
    simp only [Function.comp_apply, sourceRule, label hc]
    rfl
  · exact List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨e, he, by rw [constant]; rfl⟩⟩
  · have stored := placed.slots.entries e he
    rwa [constant, universes] at stored
  · have count := ((ok.evidence retain).ordinary mem).counts e he
    rwa [constant, universes] at count
  · have closed := (bounds e he).2.2
    rwa [constant, universes] at closed
  · intro item inside
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp inside
    exact (rhsBounds m hm c hc).2.2
  · intro item inside
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp inside
    exact refs.rhs c hc
  · exact fun item inside =>
      Support.rule_ctor_declared ok.reaches mem (i := m.recursor.index) ⟨m, hm, rfl, rfl⟩ inside

theorem nested_source (ok : Admitted ids log ds Γ) (retain : Retains key params ids log)
    {p : PublicBlock} (mem : Declaration.nested p ∈ ds) {r : RecursorRecord}
    (hr : r ∈ p.recursors) :
    RecursorSource key params log ids ds r (p.original.numUniverses + p.original.large.toNat)
      p.original.numParams p.recPrefix false := by
  obtain ⟨_, _, bounds⟩ := nestedBounds ok.reaches mem
  obtain ⟨b, placed⟩ := ok.placements retain _ mem
  obtain ⟨b', rules⟩ := ok.rules retain _ mem
  have evidence := (ok.evidence retain).nested mem
  have here : r.constant ∈ p.constants ∧
      Stored b ids r.constant.index (p.original.numUniverses + p.original.large.toNat)
        r.constant.type ∧
      CountAt ids log r.constant.index (p.original.numUniverses + p.original.large.toNat) := by
    rcases List.mem_append.mp hr with original | auxiliary
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp original
      obtain ⟨e, he, constant, universes⟩ := recursor_entry hm
      have stored := placed.slots.entries e he
      have count := evidence.original.counts e he
      rw [constant, universes] at stored count
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨e, he, constant⟩), stored, count⟩
    · exact ⟨List.mem_append_right _ (List.mem_map_of_mem auxiliary),
        placed.slots.auxiliary r auxiliary, evidence.auxiliary r auxiliary⟩
  refine ⟨?_, ?_, ⟨b, here.2.1⟩, ⟨b', rules r hr⟩, here.2.2,
    ((ok.fields retain).nested mem).recursor r hr, (bounds r hr).1, (bounds r hr).2,
    Support.nested_supported ok.reaches mem r hr, ?_⟩
  · refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨.nested p, List.mem_reverse.mpr mem, rfl⟩, ?_⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · exact List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨_, here.1, rfl⟩⟩
  · exact fun item inside =>
      Support.rule_ctor_declared ok.reaches mem (i := r.constant.index) ⟨r, hr, rfl, rfl⟩ inside

end VLean.EndToEnd.Match
