import Proof.K.History.Evidence.DirectRules.Loop
import Proof.K.History.Evidence.DirectFields.Header
import Proof.K.History.Evidence.Direct
import Proof.K.History.Evidence.RuleTable

/-! The rule tables of the blocks of AIR 213 and AIR 214.

The recursor of a decoded block of the empty rule or of a direct rule owns the
ordered rules of the block (`FamilyRules`). The row that declares the recursor
counts the rules in its interface (`Batch.CountsRules`), and the row of the
constructor loop at each position gives the rule of its constructor. The rows do
not depend on the multiplicities of the messages on buses 81 to 85, and the
block need not be in the history. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Core Core.Families Expressions
open Family.DirectBatch (DirectBlock)

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}
  {ids : Assignment}

/-- The rule tables of a block do not depend on its names. -/
theorem rules_named {B : Block} {f : Nat → ConLeche.Name} (h : FamilyRules b ids B) :
    FamilyRules b ids (nameBlock f B) := by
  intro m mem
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
  have own := h x inside
  simpa only [nameMember, nameConstant, List.map_map, Function.comp_def, nameConstructor] using own

section
variable (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)

omit layout setup checks in
/-- The recursor of the empty rule has no rule. -/
theorem empty_rules (counts : b.CountsRules) {name : Digest → ConLeche.Name}
    (y : Batch.Package b) (own : Family.Empty.IsRoute y.route) :
    FamilyRules b ids (b.emptyBlock ids name y.frame) := by
  intro m mem
  cases List.mem_singleton.mp mem
  refine ⟨?_, fun at_ => by cases at_⟩
  have found := counts (p := Slot.FamilyIds.places[4]) (List.getElem_mem _) rfl y.member
    (y.active.airId.trans own.1) y.active.accepted y.active.included
    (show cell y.frame.cur 0 = 1 from own.2 ▸ y.active.live)
  change RuleCount log (ids.address (ids.slot _)) 0
  rw [ids.address_slot]
  exact found

include layout setup checks

/-- The recursor of a direct rule has one rule for each constructor, in a
positive sort or in `Prop`. -/
theorem direct_rules (fields : Family.RuleFields.checkInventory key = true) (counts : b.CountsRules)
    {K : Family.Constructors.Key} {last first : F} (x : DirectBlock b ids K last first)
    {nameOf : List F → ConLeche.Name} : FamilyRules b ids (x.block nameOf) := by
  intro m mem
  cases List.mem_singleton.mp mem
  constructor
  · obtain ⟨t, j, a, r, head⟩ := head_row layout setup checks.rules x
    obtain ⟨out, accepted, included⟩ := head.place.checked b.evaluated.evaluation
    have cover := (Generated.decodeCircuitChecked_iff.mp
      (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1).2
    have airId : a.id = 213 := (HeightLimit.covers_at cover head.place.1).1
    have mem := List.mem_of_getElem? head.place.1
    have found : RuleCount log (Address.read b.w.traces (cell r.cur 48)) (cell r.cur 36).val := by
      cases t
      · exact counts (p := Slot.FamilyIds.places[6]) (List.getElem_mem _) rfl mem airId accepted included head.live
      · exact counts (p := Slot.FamilyIds.places[8]) (List.getElem_mem _) rfl mem airId accepted included head.live
    rw [head.recursor, head.count] at found
    change RuleCount log (ids.address (ids.slot (Address.read b.w.traces K.recursor))) _
    rw [ids.address_slot]
    simpa only [Family.Constructors.member, List.length_map] using found
  · intro j item at_
    simp only [Family.Constructors.member, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at at_
    obtain ⟨y, listed, rfl⟩ := at_
    obtain ⟨_, close⟩ := x.decoded.closing
    obtain ⟨_, sent⟩ := close.loop
    obtain ⟨rows, found⟩ := rule_rows (checks.rules.direct.setting layout setup b ids) fields
      checks.members.sealed layout.privacy x.decoded.header sent
    obtain ⟨z, ⟨q, index, count, given, position, number⟩, slot, same, body⟩ :=
      gives_of_whole x.decoded.whole found listed
    exact ⟨q, K.recursor, index, z.slot, count, z.rhs, given, rfl, position, slot, number.trans same, body⟩

/-- **The rule tables of a decoded block of AIR 213 or 214.** The interface at
the address of its recursor has one rule for each constructor, and the batch has
a row that gives each of these rules. This holds for every decoded block of the
batch, before or after the block is admitted, and for every multiplicity of its
rule digests. -/
theorem Decoded.rules (fields : Family.RuleFields.checkInventory key = true) (counts : b.CountsRules)
    (s : Decoded b ids) : FamilyRules b ids s.block := by
  cases s with
  | empty y own => exact rules_named (empty_rules counts y own)
  | direct x => exact rules_named (direct_rules layout setup checks fields counts x)

end
end VLean.K.History.Direct

#print axioms VLean.K.History.Direct.rule_rows
#print axioms VLean.K.History.Direct.gives_of_whole
#print axioms VLean.K.History.Direct.empty_rules
#print axioms VLean.K.History.Direct.direct_rules
#print axioms VLean.K.History.Direct.Decoded.rules
