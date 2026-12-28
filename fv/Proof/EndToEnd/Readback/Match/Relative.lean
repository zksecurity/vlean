import Proof.EndToEnd.Readback.Match.Relative.Slot
import Proof.K.History.Evidence.RuleRead

/-! The type and the rules in the interface of a stored member.

A consumer opens the address of a member to its interface and reads the digests
there with the ordinary log decoder. These digests are relative to the block, so
the decoder uses the slots of `relativeSlot` for the bound root of the address.

- `stored_type`: the type digest reads as the type that the batch stores.
  `stored_interface` gives such an interface for every stored member.
- `table_rule`: a rule digest at a position of the interface opens to the field
  count, the constructor and the right side of the item at this position of the
  `RuleTable`. The table may belong to an auxiliary recursor, whose constructors
  are members of another block.
- `nested_rule`: this for every recursor of a nested block. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Match
open Swirl J0 K K.Expressions
open K.History (Assignment Batch Layout RuleTable NestedRules)
open K.History.Reuse (Stored UnderRoot)
open K.History.Batch (PackageChecks)
open K.Slot.FamilyIds (Exposes)
open Core.Families.Nested (RuleRecord RecursorRecord PublicBlock)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {bound info header name type digest : J0.Digest} {rules : List J0.Digest} {i j u : Nat}

/-- The address of a stored member opens under a bound root to an interface with a
type digest, and this digest reads as the stored type. So the hypotheses of
`stored_type` hold for some root and interface of every stored member. -/
theorem stored_interface (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key) {e : VLean.Expr}
    (stored : Stored b ids i u e) :
    ∃ (bound info header name type : J0.Digest) (rules : List J0.Digest),
      UnderRoot log bound (ids.address i) ∧ Exposes log (ids.address i) info ∧
      Absorb log J0.zero (header :: name :: type :: rules) info ∧
      readDigest log (K.Judgment.references log (relativeSlot log ids.slot bound)) type = e := by
  obtain ⟨id, _, _, _, _, _, _, _, _, kind, declared, sent, slot, _, rfl⟩ := stored
  have address : Address.read b.w.traces id = ids.address i := by
    rw [← slot]
    exact (ids.address_slot _).symm
  obtain ⟨_, _, bound, info, own, exposed, header, name, type, rules, opened, asked⟩ :=
    K.Family.MemberType.type_of_slot b layout setup checks.common.relative checks.memberTypes sent kind declared
  exact ⟨bound, info, header, name, type, rules, ⟨_, _, _, address ▸ own.address⟩, address ▸ exposed, opened,
    (reads_relative b layout setup checks ids own asked).eq⟩

/-- The type digest in the interface of a stored member reads as its type. -/
theorem stored_type (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key) {e : VLean.Expr}
    (stored : Stored b ids i u e) (under : UnderRoot log bound (ids.address i))
    (exposed : Exposes log (ids.address i) info)
    (opened : Absorb log J0.zero (header :: name :: type :: rules) info) :
    readDigest log (K.Judgment.references log (relativeSlot log ids.slot bound)) type = e := by
  obtain ⟨_, _, _, _, _, _, under', exposed', opened', reads⟩ :=
    stored_interface b layout setup checks stored
  obtain rfl := under.eq setup.good under'
  obtain rfl := exposed.eq setup.good exposed'
  have same := (blocks_of_absorb setup.good opened').symm.trans (blocks_of_absorb setup.good opened)
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, rfl, _⟩ := same
  exact reads

/-- A rule digest in the interface of a recursor opens to the item at its
position in the rule table. -/
theorem table_rule (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key)
    {items : List RuleRecord} (table : RuleTable b ids i items)
    (under : UnderRoot log bound (ids.address i)) (exposed : Exposes log (ids.address i) info)
    (opened : Absorb log J0.zero (header :: name :: type :: rules) info)
    (rule : rules[j]? = some digest) :
    ∃ (item : RuleRecord) (count : F) (ref body : J0.Digest), items[j]? = some item ∧
      Absorb log J0.zero [71 :: count :: List.replicate 6 0, ref, body] digest ∧
      count.val = item.numFields ∧ relativeSlot log ids.slot bound ref = item.ctor ∧
      readDigest log (K.Judgment.references log (relativeSlot log ids.slot bound)) body = item.rhs := by
  obtain ⟨_, exposed', _, _, _, _, opened', size⟩ := table.size
  obtain rfl := exposed.eq setup.good exposed'
  have same := (blocks_of_absorb setup.good opened').symm.trans (blocks_of_absorb setup.good opened)
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, _, rfl⟩ := same
  have inside : j < items.length := size ▸ (List.getElem?_eq_some_iff.mp rule).1
  have item := List.getElem?_eq_getElem inside
  obtain ⟨_, recursor, _, _, _, _, sent, slot, rfl, ctor, count, rhs⟩ := table.rows item
  have address : Address.read b.w.traces recursor = ids.address i := by
    rw [← slot]
    exact (ids.address_slot _).symm
  obtain ⟨_, exposed', _, _, _, _, opened', _, at_, ref, body, reference, asked, opens⟩ :=
    K.Family.Common.exposed_of_provided b layout setup checks.common sent
  rw [address] at exposed'
  obtain rfl := exposed.eq setup.good exposed'
  have same := (blocks_of_absorb setup.good opened').symm.trans (blocks_of_absorb setup.good opened)
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, _, rfl⟩ := same
  obtain rfl := Option.some.inj (at_.symm.trans rule)
  obtain ⟨_, _, own⟩ := K.Family.Relative.recursor_bound b layout setup checks.common.relative sent
  obtain rfl := bound_root setup.good own address under
  exact ⟨_, _, ref, body, item, opens, count,
    (relativeSlot_refers b layout setup checks own ⟨_, reference, rfl⟩).trans ctor,
    (reads_relative b layout setup checks ids own asked).eq.trans rhs⟩

/-- `table_rule` for every recursor of a nested block, auxiliary recursors
included. -/
theorem nested_rule (b : Batch key params log) (layout : Layout key)
    (setup : K.History.Setup params log) (checks : PackageChecks key)
    {p : PublicBlock} (tables : NestedRules b ids p)
    {r : RecursorRecord} (member : r ∈ p.recursors)
    (under : UnderRoot log bound (ids.address r.constant.index))
    (exposed : Exposes log (ids.address r.constant.index) info)
    (opened : Absorb log J0.zero (header :: name :: type :: rules) info)
    (rule : rules[j]? = some digest) :
    ∃ (item : RuleRecord) (count : F) (ref body : J0.Digest), r.rules[j]? = some item ∧
      Absorb log J0.zero [71 :: count :: List.replicate 6 0, ref, body] digest ∧
      count.val = item.numFields ∧ relativeSlot log ids.slot bound ref = item.ctor ∧
      readDigest log (K.Judgment.references log (relativeSlot log ids.slot bound)) body = item.rhs :=
  table_rule b layout setup checks (tables r member) under exposed opened rule

end VLean.EndToEnd.Match

#print axioms VLean.EndToEnd.Match.stored_interface
#print axioms VLean.EndToEnd.Match.stored_type
#print axioms VLean.EndToEnd.Match.table_rule
#print axioms VLean.EndToEnd.Match.nested_rule
