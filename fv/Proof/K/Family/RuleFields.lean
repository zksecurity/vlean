import Proof.K.Family.RuleFields.Local

/-! The rules that a batch computes are in the interfaces that the addresses of
their recursors commit to.

Bus 82 and the interface do not hold the same digest for a rule. The digest on
bus 82 opens to the address of the constructor and to the digest of the right
side. An address commits to the interface root of its block, so an interface
cannot contain the addresses of the block. Its rule opens to a reference to the
constructor and to a relative digest of the right side, with the same field count.

- `row_rule`: every row that computes a rule digest has its rule in the exposed
  interface, at the position of the rule. No request on bus 82 is needed.
- `item_rule`: the same for `RecItem.LocalItem`, with the opening of its digest.
- `Exposed.unique`: two such rules at one address and position have the same field
  count, reference and relative right side, in one batch or in two.
- `digest_not_exposed`: the digest of a `LocalItem` is not the rule at its
  position, unless the rule belongs to an auxiliary recursor. -/

set_option autoImplicit false
namespace VLean.K.Family.RuleFields
open Swirl J0 Expressions ExportCore
open Slot.FamilyIds (Exposes)
open RecItem (LocalPlan localPlans LocalItem LocalRow Opens header)

/-- The interface that the address of the recursor commits to has this rule at the
position `index`, computed at the rank `q` of the block. -/
def ExposedAt (traces : List (Option Trace)) (events : List Event) (log : Log)
    (recursor index q ctor count rhs : F) : Prop :=
  ∃ info, Exposes log (Address.read traces recursor) info ∧
    ∃ header name type rules, Absorb log zero (header :: name :: type :: rules) info ∧
      ∃ rule, rules[index.val]? = some rule ∧ Relative traces events log q ctor count rhs rule

def Exposed (traces : List (Option Trace)) (events : List Event) (log : Log)
    (recursor index ctor count rhs : F) : Prop :=
  ∃ q, ExposedAt traces events log recursor index q ctor count rhs

/-- One address and position have one rule: the field count, the reference to the
constructor and the relative digest of the right side agree. The two sides may
come from different batches that share the log. -/
theorem Exposed.unique {log : Log} (good : ¬Bad log) {traces traces' : List (Option Trace)}
    {events events' : List Event} {recursor recursor' index index' ctor ctor' count count' rhs rhs' : F}
    (h : Exposed traces events log recursor index ctor count rhs)
    (h' : Exposed traces' events' log recursor' index' ctor' count' rhs')
    (address : Address.read traces recursor = Address.read traces' recursor') (position : index = index') :
    count = count' ∧ ∃ q q' ref body,
      Reference traces events log q ctor ref ∧ Reference traces' events' log q' ctor' ref ∧
      ((136, q :: rhs :: body), (1 : F)) ∈ events ∧ ((136, q' :: rhs' :: body), (1 : F)) ∈ events' := by
  obtain ⟨q, info, exposed, _, _, _, rules, opens, rule, at_, ref, body, reference, term, opened⟩ := h
  obtain ⟨q', info', exposed', _, _, _, rules', opens', rule', at', ref', body', reference', term', opened'⟩ := h'
  rw [← address] at exposed'
  cases exposed.eq good exposed'
  have same := (blocks_of_absorb good opens).symm.trans (blocks_of_absorb good opens')
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, _, rfl⟩ := same
  rw [position, at', Option.some.injEq] at at_
  subst at_
  obtain ⟨rfl, rfl, rfl⟩ := opened.unique good opened'
  exact ⟨rfl, q, q', ref, body, reference, reference', term, term'⟩

/-- Two local references with one digest name the same coordinates. -/
theorem local_reference_unique {log : Log} (good : ¬Bad log) {role role' i i' j j' : F} {d : Digest}
    (h : Absorb log zero [[60, role, i, j, 0, 0, 0, 0]] d)
    (h' : Absorb log zero [[60, role', i', j', 0, 0, 0, 0]] d) : role = role' ∧ i = i' ∧ j = j' := by
  have eq := (blocks_of_absorb good h).symm.trans (blocks_of_absorb good h')
  simpa only [List.cons.injEq, and_true, true_and] using eq

variable {key : OracleCircuit} {params : Array F} {log : Log} {p : LocalPlan} {a : Air} {r : Frame}
  {out : List Event} {recursor index : F} {digest : Digest}

/-- The rule of an active row is in the exposed interface of its recursor. Except
for an auxiliary recursor, its constructor belongs to the block of the interface. -/
theorem row_rule (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Slot.FamilyIds.Checks key)
    (fields : checkInventory key = true) (listed : p ∈ localPlans) (mem : a ∈ key.circuit.airs)
    (airId : a.id = p.air) (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ b.events)
    (live : cell r.cur p.gate = 1) :
    ∃ q, ExposedAt b.w.traces b.events log (cell r.cur p.recursor) (total params r p.index) q
        (cell r.cur p.ctor) (total params r p.count) (cell r.cur p.rhs) ∧
      (p.gate ≠ 55 → OfBlock b.events q (cell r.cur p.ctor)) := by
  obtain ⟨_, replay⟩ := setup.replay
  rw [← givers_plans] at listed
  obtain ⟨g, among, rfl⟩ := List.mem_map.mp listed
  have give := giver_gives among b.evaluated fields checks.sealed layout.privacy mem airId accepted included live
  simp only [Giver.message, List.map_cons, List.map_nil, total] at give
  obtain ⟨t, active, rank, slot, header, name, type, rules, opens, rule, at_, relative⟩ :=
    rule_in_interface b.evaluated fields checks.inventory layout.judgments.addresses b.logged give
  have exposed := kind_exposes b.evaluated fields checks.inventory layout.judgments.get checks.sealed
    layout.privacy replay b.logged active
  rw [slot] at exposed
  exact ⟨_, ⟨_, exposed, header, name, type, rules, opens, rule, at_, relative⟩,
    giver_block among b.evaluated fields mem airId accepted included live⟩

/-- The rule of a checked provider row of bus 82, with the opening of its digest. -/
theorem local_rule (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Slot.FamilyIds.Checks key)
    (fields : checkInventory key = true)
    (item : LocalRow key params b.w.traces b.events log recursor index digest p a r out) :
    ∃ q ctor count rhs hash, Opens log count (Address.read b.w.traces ctor) hash digest ∧
      ((29, rhs :: hash), (1 : F)) ∈ b.events ∧
      ExposedAt b.w.traces b.events log recursor index q ctor count rhs ∧
      (p.gate ≠ 55 → OfBlock b.events q ctor) := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨q, exposed, own⟩ := row_rule b layout setup checks fields item.plan item.air item.airId
    item.accepted item.included item.live
  obtain ⟨address, body⟩ := plan_operands b.evaluated layout.judgments.addresses item.plan item.checked
    item.accepted item.included item.live
  have opens := p.opens replay b.logged item.checked item.accepted item.included item.live
  rw [← address, item.digestEq] at opens
  rw [item.slot, item.position] at exposed
  exact ⟨q, _, _, _, _, opens, body, exposed, own⟩

/-- The interface that the address of the recursor commits to has the rule of a
local item at its position. The rule has the operands of the digest on bus 82, and
it is relative to the block. -/
theorem item_rule (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Slot.FamilyIds.Checks key)
    (fields : checkInventory key = true)
    (item : LocalItem key params b.w.traces b.events log recursor index digest) :
    ∃ ctor count rhs hash, Opens log count (Address.read b.w.traces ctor) hash digest ∧
      ((29, rhs :: hash), (1 : F)) ∈ b.events ∧
      Exposed b.w.traces b.events log recursor index ctor count rhs := by
  obtain ⟨p, a, r, out, item⟩ := item
  obtain ⟨q, ctor, count, rhs, hash, opens, body, exposed, _⟩ := local_rule b layout setup checks fields item
  exact ⟨ctor, count, rhs, hash, opens, body, q, exposed⟩

/-- The digest on bus 82 is not the rule of the exposed interface, for every
provider except the rules of auxiliary recursors. The interface refers to the
constructor by its coordinates, and the digest contains its address. -/
theorem digest_not_exposed (b : History.Batch key params log) (layout : History.Layout key)
    (setup : History.Setup params log) (checks : Slot.FamilyIds.Checks key)
    (fields : checkInventory key = true)
    (item : LocalRow key params b.w.traces b.events log recursor index digest p a r out)
    (own : p.gate ≠ 55) :
    ¬∃ info, Exposes log (Address.read b.w.traces recursor) info ∧
      ∃ header name type rules, Absorb log zero (header :: name :: type :: rules) info ∧
        rules[index.val]? = some digest := by
  rintro ⟨info', exposed', _, _, _, rules', opens', at'⟩
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨q, ctor, count, rhs, hash, opened, _, ⟨info, exposed, _, _, _, rules, opens, rule, at_,
    ref, body, reference, _, relative⟩, block⟩ := local_rule b layout setup checks fields item
  cases exposed.eq setup.good exposed'
  have same := (blocks_of_absorb setup.good opens).symm.trans (blocks_of_absorb setup.good opens')
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, _, rfl⟩ := same
  rw [at', Option.some.injEq] at at_
  subst at_
  obtain ⟨_, eq, _⟩ := opened.unique setup.good relative
  obtain ⟨_, _, _, _, _, _, _, record⟩ := block own
  obtain ⟨_, _, _, _, _, _, rank, _, record', cases_⟩ := reference
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  have fieldsEq := Stores.lookup_agree b.evaluated.decoded b.evaluated.stores b.evaluated.evaluation balance ext
    (by decide) record record'
  simp only [List.cons.injEq] at fieldsEq
  have rankEq : rank = q := fieldsEq.2.2.2.2.2.2.1.symm
  rcases cases_ with ⟨_, role, i, j, asked, coordinates⟩ | ⟨other, _⟩
  · obtain ⟨_, _, _, _, published⟩ := published_of_request b.evaluated checks.inventory asked
    obtain ⟨_, _, _, _, _, address⟩ :=
      published.opens b.evaluated fields checks.sealed layout.privacy replay b.logged
    rw [eq] at address
    have blocks := (blocks_of_absorb setup.good address).symm.trans (blocks_of_absorb setup.good coordinates)
    exact absurd (congrArg List.length blocks) (by simp)
  · exact other rankEq

end VLean.K.Family.RuleFields

#print axioms VLean.K.Family.RuleFields.row_rule
#print axioms VLean.K.Family.RuleFields.item_rule
#print axioms VLean.K.Family.RuleFields.Exposed.unique
#print axioms VLean.K.Family.RuleFields.digest_not_exposed
