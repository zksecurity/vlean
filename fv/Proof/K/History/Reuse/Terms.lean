import Proof.K.History.Reuse.Terms.Rules
import Proof.K.History.Installation

/-! Blocks that share a slot have the same types and the same rules.

A later batch may admit a block again at the slots of an earlier declaration.
The two blocks then have the same constant types at each slot, and the same
ordered rules at each recursor. The batches that place the blocks and the
batches that record their rules may all differ. Names and flags are not
compared. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock RecursorRecord)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {b b' t t' : Batch key params log} {p p' : PublicBlock}

theorem recursor_constant {r : RecursorRecord} (mem : r ∈ p.recursors) : r.constant ∈ p.constants := by
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨m, hit, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, at_⟩ := List.getElem?_of_mem hit
    exact mem_constants.mpr (.recursor at_)
  · obtain ⟨_, at_⟩ := List.getElem?_of_mem mem
    exact mem_constants.mpr (.auxiliary at_)

/-- Every constant of a placed block has a slot record with its type. -/
theorem Slots.stored (slots : Slots b ids p) {c : Constant} (mem : c ∈ p.constants) :
    ∃ u, Stored b ids c.index u c.type := by
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨e, hit, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, slots.entries e hit⟩
  · obtain ⟨a, hit, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, slots.auxiliary a hit⟩

/-- If two blocks share the address of a constant, every recursor of the first
has the address of a recursor of the second. -/
theorem Shape.overlap_recursor (left : Shape ids log p) (right : Shape ids log p')
    (good : ¬J0.Bad log) (funLog : J0.Functional log)
    (shared : ∃ c ∈ p.constants, ∃ d ∈ p'.constants, ids.address c.index = ids.address d.index) :
    ∀ r ∈ p.recursors, ∃ s ∈ p'.recursors,
      ids.address r.constant.index = ids.address s.constant.index := by
  obtain ⟨c, hc, d, hd, eq⟩ := shared
  obtain ⟨m, mem, m', mem', former⟩ := left.common_former good funLog right hc hd eq
  have same := left.same_members good funLog right mem mem' former
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨n, hit, rfl⟩ := List.mem_map.mp hr
    obtain ⟨_, at_⟩ := List.getElem?_of_mem hit
    obtain ⟨n', at', eq⟩ := same.get at_
    have hit' := List.mem_of_getElem? at'
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hit'),
      left.recursor_address good funLog right hit hit' eq⟩
  · obtain ⟨i, at_⟩ := List.getElem?_of_mem hr
    have inside : i < p'.auxiliary.length :=
      left.auxiliary_length good funLog right same mem ▸ (List.getElem?_eq_some_iff.mp at_).1
    have at' := List.getElem?_eq_getElem inside
    exact ⟨_, List.mem_append_right _ (List.mem_of_getElem? at'),
      left.auxiliary_address good funLog right same at_ at'⟩

/-- Two placed blocks that share a slot have the same types at the slots of
the first block, and the same rules at its recursors. -/
theorem Placed.terms (layout : Layout key) (setup : Setup params log)
    (checks : Batch.PackageChecks key) (left : Placed b ids p) (right : Placed b' ids p')
    (rules : NestedRules t ids p) (rules' : NestedRules t' ids p')
    (shared : ∃ c ∈ p.constants, ∃ d ∈ p'.constants, c.index = d.index) :
    (∀ c ∈ p.constants, ∃ d ∈ p'.constants, c.index = d.index ∧ c.type = d.type) ∧
      (∀ r ∈ p.recursors, ∃ s ∈ p'.recursors,
        r.constant.index = s.constant.index ∧ r.rules = s.rules) := by
  constructor
  · intro c hc
    obtain ⟨d, hd, eq⟩ := left.shape.overlap_of_addressed right.shape setup.good setup.functional
      left.slots.addressed right.slots.addressed shared c hc
    obtain ⟨_, here⟩ := left.slots.stored hc
    obtain ⟨_, there⟩ := right.slots.stored hd
    exact ⟨d, hd, eq, (Stored.unique layout setup checks.reuse here (eq ▸ there)).2⟩
  · intro r hr
    obtain ⟨c, hc, d, hd, eq⟩ := shared
    obtain ⟨s, hs, same⟩ := left.shape.overlap_recursor right.shape setup.good setup.functional
      ⟨c, hc, d, hd, congrArg ids.address eq⟩ r hr
    have index : r.constant.index = s.constant.index := by
      rw [← left.slots.addressed _ (recursor_constant hr), same,
        right.slots.addressed _ (recursor_constant hs)]
    exact ⟨s, hs, index, (rules r hr).unique layout setup checks.common (index ▸ rules' s hs)⟩

end VLean.K.History.Reuse

#print axioms VLean.K.History.Reuse.Shape.overlap_recursor
#print axioms VLean.K.History.Reuse.Placed.terms
