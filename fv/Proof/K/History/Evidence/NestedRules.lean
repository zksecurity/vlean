import Proof.K.History.Evidence.Nested
import Proof.K.History.Evidence.NestedRules.Rows
import Proof.K.History.Evidence.RuleTable
import Proof.K.Family.RuleFields

/-! The rule tables of a nested block that a batch checks.

Each recursor of the block, original or auxiliary, has a row of AIR 242 that
declares it. The last field that this row gives on bus 133 is the number of its
rules, so the interface at the address of the recursor has as many rules
(`nested_rule_count`). Each rule has a row of selector 54 or 55, which gives its
fields once on bus 134 (`nested_rule_given`).

Neither step reads a multiplicity. A recursor without rules, and a rule or a
recursor that no other row looks up, are covered as well. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Expressions Core.Families Core.Families.Nested
open Nested Nested.Formation
open Family.Parent (ParentChecks)
open Header (RecData RuleData)
open NestedFields

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {H : Header.Tables} {r : Frame} {j : Nat}

/-- A declaration row of a recursor in AIR 242 counts the rules of the
interface at the address of its slot. -/
private theorem count_of_row (counts : b.CountsRules) {p : Slot.FamilyIds.Place}
    (listed : p ∈ Slot.FamilyIds.places) (role : p.role = 2) (air : p.air = 242) {m : LevelNorm.Member}
    (gate : m.selector = p.gate) {i : Nat} {ra : Frame}
    (own : Header.Row key params b.w.publicValues b.w.traces b.events m i ra) :
    RuleCount log (Address.read b.w.traces (cell ra.cur p.slot))
      ((p.fields.map (total params ra))[6]?.getD 0).val := by
  obtain ⟨a, place⟩ := own.place
  obtain ⟨out, accepted, included⟩ := place.checked b.evaluated.evaluation
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1).2
  exact counts listed role (List.mem_of_getElem? place.1)
    ((HeightLimit.covers_at cover place.1).1.trans air.symm) accepted included (gate ▸ own.active.live)

/-- A rule row of AIR 242 gives the fields of its rule once. -/
private theorem given_of_row (layout : Layout key) (sealed : Family.Seal.checkInventory key = true)
    (rules : Family.RuleFields.checkInventory key = true) {g : Family.RuleFields.Giver}
    (listed : g ∈ Family.RuleFields.givers) (air : g.plan.air = 242) {m : LevelNorm.Member}
    (gate : m.selector = g.plan.gate) {i : Nat} {ra : Frame}
    (own : Header.Row key params b.w.publicValues b.w.traces b.events m i ra) :
    ((134, g.message.map (total params ra)), (-1 : F)) ∈ b.events := by
  obtain ⟨a, place⟩ := own.place
  obtain ⟨out, accepted, included⟩ := place.checked b.evaluated.evaluation
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1).2
  exact Family.RuleFields.giver_gives listed b.evaluated rules sealed layout.privacy
    (List.mem_of_getElem? place.1) ((HeightLimit.covers_at cover place.1).1.trans air.symm) accepted included
    (gate ▸ own.active.live)

section Header
variable (publication : Publication.checkInventory key = true)
  (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
  (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
include publication row base

/-- The interface of each recursor of the tables has the number of its rules. -/
theorem nested_rule_count (counts : b.CountsRules) {n : Nat} {x : RecData} (at_ : H.recs[n]? = some x) :
    RuleCount log (Address.read b.w.traces x.slot) x.rules.length := by
  have header := Publication.header_checked publication
  obtain ⟨i, ra, ⟨own, block, first, position⟩ | ⟨own, block, first, position⟩⟩ :=
    recursor_placed b.evaluated publication row base (List.getElem?_eq_some_iff.mp at_).1
  · have read := own.active.request (bus := 228)
      (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
      (List.mem_append_left _ (by decide))
    simp only [List.map_cons, List.map_nil, total, block, first] at read
    obtain ⟨x', at', slot, _, _, size, _⟩ := base.rec_read b.evaluated header row read
    rw [position, at_] at at'
    cases at'
    rw [slot, size]
    exact b.count_of_row counts (p := Slot.FamilyIds.places[12]) (List.getElem_mem _) rfl rfl rfl own
  · have read := own.active.request (bus := 228)
      (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
      (List.mem_append_left _ (by decide))
    simp only [List.map_cons, List.map_nil, total, block, first] at read
    obtain ⟨x', at', slot, _, _, size, _⟩ := base.rec_read b.evaluated header row read
    rw [position, at_] at at'
    cases at'
    rw [slot, size]
    exact b.count_of_row counts (p := Slot.FamilyIds.places[14]) (List.getElem_mem _) rfl rfl rfl own

/-- The batch gives the fields of each rule of the tables once, at the position
of the rule and under the slot of its recursor. -/
theorem nested_rule_given (layout : Layout key) (sealed : Family.Seal.checkInventory key = true)
    (rules : Family.RuleFields.checkInventory key = true) {i n : Nat} {x : RecData} {y : RuleData}
    (at_ : H.recs[i]? = some x) (ruleAt : x.rules[n]? = some y) :
    ∃ q index, index.val = n ∧ ((134, [q, x.slot, index, y.ctor, y.numFields, y.rhs]), (-1 : F)) ∈ b.events := by
  have header := Publication.header_checked publication
  obtain ⟨p, ra, ⟨own, block, first, position, ordinal⟩ | ⟨own, block, first, position, ordinal⟩⟩ :=
    rule_placed b.evaluated publication row base at_ (List.getElem?_eq_some_iff.mp ruleAt).1
  · have recs := own.active.request (bus := 228)
      (message := [c 67, c 116, c 128, c 200, c 194, c 224, c 197, c 227, c 182, c 185])
      (List.mem_append_left _ (by decide))
    have entry := own.active.request (bus := 229)
      (message := [c 67, c 116, c 128, c 134, c 74, c 152, c 242, c 119]) (List.mem_append_left _ (by decide))
    simp only [List.map_cons, List.map_nil, total, block, first] at recs entry
    obtain ⟨x', at', slot, _⟩ := base.rec_read b.evaluated header row recs
    rw [position, at_] at at'
    cases at'
    obtain ⟨x', y', at', ruleAt', ctor, fields, rhs, _⟩ := base.rule_read b.evaluated header row entry
    rw [position, at_] at at'
    cases at'
    rw [ordinal, ruleAt] at ruleAt'
    cases ruleAt'
    rw [slot, ctor, fields, rhs]
    exact ⟨cell ra.cur 258, _, ordinal, b.given_of_row layout sealed rules
      (g := Family.RuleFields.givers[4]'(by decide)) (List.getElem_mem _) rfl rfl own⟩
  · have recs := own.active.request (bus := 228)
      (message := [c 67, c 98, c 110, c 179, c 173, c 203, c 176, c 206, c 161, c 164]) (by decide)
    have entry := own.active.request (bus := 229)
      (message := [c 67, c 98, c 110, c 116, c 74, c 131, c 221, c 101]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first] at recs entry
    obtain ⟨x', at', slot, _⟩ := base.rec_read b.evaluated header row recs
    rw [position, at_] at at'
    cases at'
    obtain ⟨x', y', at', ruleAt', ctor, fields, rhs, _⟩ := base.rule_read b.evaluated header row entry
    rw [position, at_] at at'
    cases at'
    rw [ordinal, ruleAt] at ruleAt'
    cases ruleAt'
    rw [slot, ctor, fields, rhs]
    exact ⟨cell ra.cur 237, _, ordinal, b.given_of_row layout sealed rules
      (g := Family.RuleFields.givers[5]'(by decide)) (List.getElem_mem _) rfl rfl own⟩

end Header

/-- **The rule tables of a checked nested block.** Each recursor, original or
auxiliary, has its ordered rules, and its interface has no other rules. -/
theorem nested_rules (layout : Layout key) (setup : Setup params log) (checks : ParentChecks key)
    (row : Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j r)
    (base : Header.Recovers key params b.w.publicValues b.w.traces b.events r H)
    (interfaces : Slot.FamilyIds.Checks key) (rules : Family.RuleFields.checkInventory key = true)
    (counts : b.CountsRules) : NestedRules b ids (b.nestedBlock ids H r) := by
  have publication := checks.publication
  have store : Judgment.Application.Store key params b.w.publicValues b.w.heights b.w.traces b.events
      (b.localReader ids) :=
    ⟨b.evaluated, layout.judgments.expressions, layout.judgments.arrays, (b.store ids layout setup).agrees⟩
  intro x mem
  rw [nestedBlock, Header.publicBlock_recursors ids.name (fun _ => false) store
    (Publication.header_checked publication) layout.judgments.get (b.store ids layout setup).levels row base] at mem
  obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨n, recAt⟩ := List.getElem?_of_mem inside
  constructor
  · change RuleCount log (ids.address (ids.slot (Address.read b.w.traces y.slot))) (y.rules.map _).length
    rw [ids.address_slot, List.length_map]
    exact b.nested_rule_count publication row base counts recAt
  · intro i item listed
    obtain ⟨z, ruleAt, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ listed)
    obtain ⟨q, index, position, sent⟩ :=
      b.nested_rule_given publication row base layout interfaces.sealed rules recAt ruleAt
    exact ⟨q, _, index, _, _, _, sent, rfl, position, rfl, rfl, rfl⟩

end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.nested_rule_count
#print axioms VLean.K.History.Batch.nested_rule_given
#print axioms VLean.K.History.Batch.nested_rules
