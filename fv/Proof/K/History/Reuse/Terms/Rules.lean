import Proof.K.History.Reuse.Overlap.Auxiliary
import Proof.K.Family.Common

/-! Two batches that record the rules of one recursor slot record one list.

The interface at the address of the slot fixes the number of rules. Both
batches provide a row for each position, and the rows at one position of one
address decode to the same rule. The batches may give the recursor different
local identifiers and declare it at different ranks. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock RuleRecord)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {t t' : Batch key params log}

/-- The rule table of a slot does not depend on the batch that records it. -/
theorem RuleTable.unique (layout : Layout key) (setup : Setup params log)
    (checks : Family.Common.Checks key) {i : Nat} {items items' : List RuleRecord}
    (left : RuleTable t ids i items) (right : RuleTable t' ids i items') : items = items' := by
  have size := Reuse.ruleCount_unique setup.good left.size right.size
  refine List.ext_getElem size fun j here there => ?_
  obtain ⟨_, recursor, index, ctor, count, rhs, sent, slot, position, target, fields, body⟩ :=
    left.rows (List.getElem?_eq_getElem here)
  obtain ⟨_, recursor', index', ctor', count', rhs', sent', slot', position', target', fields', body'⟩ :=
    right.rows (List.getElem?_eq_getElem there)
  obtain rfl : index = index' := Fin.ext (position.trans position'.symm)
  obtain ⟨rfl, address, same⟩ := Family.Common.interface_rule_unique t t' layout layout setup setup
    checks checks ids sent sent' (ids.distinct (slot.trans slot'.symm))
  have ctors : (t.localReader ids).slot ctor = (t'.localReader ids).slot ctor' :=
    congrArg ids.slot address
  have e₁ := target.symm.trans (ctors.trans target')
  have e₂ := fields.symm.trans fields'
  have e₃ := body.symm.trans (same.trans body')
  generalize items[j] = x at e₁ e₂ e₃ ⊢
  generalize items'[j] = y at e₁ e₂ e₃ ⊢
  cases x; cases y
  cases e₁; cases e₂; cases e₃
  rfl

/-- The rule tables of an ordinary family are the tables of its public block
without auxiliaries. -/
theorem FamilyRules.nested {B : Core.Families.Block} (rules : FamilyRules t ids B) :
    NestedRules t ids ⟨B, []⟩ := by
  intro r mem
  obtain ⟨m, hit, rfl⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_right (by simp))
  exact rules m hit

/-- The converse of `FamilyRules.nested`. -/
theorem NestedRules.family {B : Core.Families.Block} (rules : NestedRules t ids ⟨B, []⟩) :
    FamilyRules t ids B :=
  fun _ hit => rules _ (List.mem_append_left _ (List.mem_map_of_mem hit))

end VLean.K.History

#print axioms VLean.K.History.RuleTable.unique
#print axioms VLean.K.History.FamilyRules.nested
#print axioms VLean.K.History.NestedRules.family
