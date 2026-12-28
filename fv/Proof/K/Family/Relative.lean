import Proof.K.Family.Relative.Roots
import Proof.K.History.Addresses

/-! The terms of the recursor rules in an interface.

The interface of a recursor holds a digest of each right side relative to the
block. This digest determines the term once the root of the block is known.

- `term_reads`: every request on bus 136 gives a digest that opens to the term
  that the batch reads. A constant or a projection owner of the block enters by
  its coordinates, so the meaning of a reference depends on the rank.
- `reference_unique`: two references with one digest name slots with one
  address, in one batch or in two, if the roots of the two ranks agree.
- `term_unique`: so two requests with one digest read one term.
- `rule_unique`: two rules at one position of the interfaces of one address have
  the same field count, constructor address and right side.
- `common_root`: the roots agree if the batches publish the recursor with one
  address and the members of each rank have one root. The last condition is the
  only one that this file leaves open.

A batch is a `History.Batch`: its rows, its logged compressions, and for every
import the batch that produced it. No theorem here has a hypothesis on the
declarations that were admitted before. -/

set_option autoImplicit false
namespace VLean.K.Family.Relative
open Swirl J0 Expressions ExportCore
open RuleFields (Reference ExposedAt)
open RecItem (Opens)

/-- The static checks behind the terms, beyond the layout of the history. -/
structure Checks (key : OracleCircuit) : Prop where
  terms : checkInventory key = true
  rules : RuleFields.checkInventory key = true
  members : Slot.FamilyIds.checkInventory key = true
  sealed : Family.Seal.checkInventory key = true

variable {key key' : OracleCircuit} {params params' : Array F} {log : Log} {q q' id id' : F} {d ref : Digest}

/-- The roots that the two ranks commit to are the same. -/
def Common (b : History.Batch key params log) (b' : History.Batch key' params' log) (q q' : F) : Prop :=
  ∀ {x y : Digest}, Root b.w.traces b.events log q x → Root b'.w.traces b'.events log q' y → x = y

/-- A request on bus 136 opens to the term of the batch at its index. -/
theorem term_reads (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checked : checkInventory key = true) (ids : History.Assignment)
    (sent : ((136, q :: id :: d), (1 : F)) ∈ b.events) :
    Reads log (Refers ids.slot b.w.traces b.events log q) d (readExpr (b.localReader ids) b.w.traces id) := by
  obtain ⟨_, replay⟩ := setup.replay
  exact reads_of_request b.evaluated checked layout.judgments replay setup.good b.logged ids.slot sent

/-- The address of a slot is not the hash of coordinates under tag 60. -/
theorem address_not_local (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) {kind role i j : F} {tail : List F}
    (record : ((7, id :: kind :: tail), (1 : F)) ∈ b.events) :
    ¬Absorb log zero [[60, role, i, j, 0, 0, 0, 0]] (Address.read b.w.traces id) := by
  intro hash
  have tags := b.slot_tag layout setup record
  rw [Slot.Kind.tag, blocks_of_absorb setup.good hash, List.headD_cons, List.headD_cons] at tags
  exact absurd tags (by decide)

/-- Two references with one digest name slots with one address. -/
theorem reference_unique (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (checks : Checks key) (checks' : Checks key')
    (common : Common b b' q q') (h : Reference b.w.traces b.events log q id ref)
    (h' : Reference b'.w.traces b'.events log q' id' ref) :
    Address.read b.w.traces id = Address.read b'.w.traces id' := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨_, replay'⟩ := setup'.replay
  rcases reference_cases b.evaluated checks.rules checks.members checks.sealed layout.privacy replay b.logged h
    with ⟨at_, bound, root, hash⟩ | ⟨eq, _, _, record⟩ <;>
  rcases reference_cases b'.evaluated checks'.rules checks'.members checks'.sealed layout'.privacy replay'
      b'.logged h'
    with ⟨at', bound', root', hash'⟩ | ⟨eq', _, _, record'⟩
  · obtain rfl := common ⟨_, _, root⟩ ⟨_, _, root'⟩
    exact root.address_eq setup.good setup.functional root' hash hash'
  · exact (address_not_local b' layout' setup' record' (eq' ▸ hash)).elim
  · exact (address_not_local b layout setup record (eq ▸ hash')).elim
  · exact eq.symm.trans eq'

/-- Two requests with one digest read one term. The ranks, the indices and the
batches may differ. -/
theorem term_unique (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (checks : Checks key) (checks' : Checks key')
    (common : Common b b' q q') (ids : History.Assignment)
    (sent : ((136, q :: id :: d), (1 : F)) ∈ b.events) (sent' : ((136, q' :: id' :: d), (1 : F)) ∈ b'.events) :
    readExpr (b.localReader ids) b.w.traces id = readExpr (b'.localReader ids) b'.w.traces id' := by
  refine (term_reads b layout setup checks.terms ids sent).unique setup.good
    (term_reads b' layout' setup' checks'.terms ids sent') ?_
  rintro _ _ _ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩
  rw [reference_unique b b' layout layout' setup setup' checks checks' common h h']

/-- Two rules at one position of one recursor address have the same field count,
the same constructor and the same right side. -/
theorem rule_unique (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (layout : History.Layout key) (layout' : History.Layout key') (setup : History.Setup params log)
    (setup' : History.Setup params' log) (checks : Checks key) (checks' : Checks key')
    (common : Common b b' q q') (ids : History.Assignment)
    {recursor recursor' index ctor ctor' count count' rhs rhs' : F}
    (h : ExposedAt b.w.traces b.events log recursor index q ctor count rhs)
    (h' : ExposedAt b'.w.traces b'.events log recursor' index q' ctor' count' rhs')
    (address : Address.read b.w.traces recursor = Address.read b'.w.traces recursor') :
    count = count' ∧ Address.read b.w.traces ctor = Address.read b'.w.traces ctor' ∧
      readExpr (b.localReader ids) b.w.traces rhs = readExpr (b'.localReader ids) b'.w.traces rhs' := by
  obtain ⟨info, exposed, _, _, _, rules, opens, rule, at_, ref, body, reference, term, opened⟩ := h
  obtain ⟨info', exposed', _, _, _, rules', opens', rule', at', ref', body', reference', term', opened'⟩ := h'
  rw [← address] at exposed'
  cases exposed.eq setup.good exposed'
  have same := (blocks_of_absorb setup.good opens).symm.trans (blocks_of_absorb setup.good opens')
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, _, rfl⟩ := same
  rw [at', Option.some.injEq] at at_
  subst at_
  obtain ⟨rfl, rfl, rfl⟩ := opened.unique setup.good opened'
  exact ⟨rfl, reference_unique b b' layout layout' setup setup' checks checks' common reference reference',
    term_unique b b' layout layout' setup setup' checks checks' common ids term term'⟩

/-- The interface row of a recursor asks for the coordinates of its slot. So the
recursor has a root at the rank of the row. -/
theorem recursor_bound (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Checks key) {j ctor count rhs : F}
    (sent : ((134, [q, id, j, ctor, count, rhs]), (-1 : F)) ∈ b.events) :
    ∃ at_ bound, Bound b.w.traces b.events log q id at_ bound := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨r, active, rank, slot, _⟩ :=
    RuleFields.rule_in_interface b.evaluated checks.rules checks.members layout.judgments.addresses b.logged sent
  have asked := active.request (bus := 132) (message := Slot.FamilyIds.recursor.coordinates) (by decide)
  simp only [Slot.FamilyIds.Kind.coordinates, List.map_cons, List.map_nil, total, rank, slot] at asked
  obtain ⟨bound, h⟩ := bound_of_request (at_ := (Slot.FamilyIds.recursor.role, cell r.cur 26, cell r.cur 27))
    b.evaluated checks.rules checks.members checks.sealed layout.privacy replay b.logged asked
  exact ⟨_, bound, h⟩

/-- The two ranks have common roots if each has one root and both publish a member
with one address. -/
theorem common_root (b : History.Batch key params log) (b' : History.Batch key' params' log)
    (setup : History.Setup params log) {at_ at' : Slot.FamilyIds.Coords} {bound bound' : Digest}
    (h : Bound b.w.traces b.events log q id at_ bound) (h' : Bound b'.w.traces b'.events log q' id' at' bound')
    (address : Address.read b.w.traces id = Address.read b'.w.traces id')
    (single : Common b b q q) (single' : Common b' b' q' q') : Common b b' q q' := by
  intro x y root root'
  exact (single root ⟨_, _, h⟩).trans ((h.eq setup.good h' address).2.trans (single' ⟨_, _, h'⟩ root'))

end VLean.K.Family.Relative

#print axioms VLean.K.Family.Relative.term_reads
#print axioms VLean.K.Family.Relative.reference_unique
#print axioms VLean.K.Family.Relative.term_unique
#print axioms VLean.K.Family.Relative.rule_unique
#print axioms VLean.K.Family.Relative.recursor_bound
#print axioms VLean.K.Family.Relative.common_root
