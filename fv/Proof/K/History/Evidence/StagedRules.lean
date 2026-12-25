import Proof.K.Family.RuleFields
import Proof.K.History.Evidence.RuleTable
import Proof.K.History.Evidence.StagedFields

/-! The rule tables of an ordinary block, from its seal.

Each constructor row of the seal gives the fields of its rule once on bus 134.
The seal lists these rows in the order of the constructors, and the position
that a row gives is its place in this list. The row of the member gives the
number of its constructors to the interface of the recursor, so this interface
has no other rule. The rows are the declarations themselves, so the result holds
also when no row of the batch requests a rule on bus 82, and the multiplicities
of all rule digests are zero. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Expressions ExportCore
open Family (Seal.Row Seal.Entry)
open Family.RuleFields (givers giver_gives)
open Slot.FamilyIds (places)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {r : Frame} {j : Nat} {es : List Seal.Entry} {e : Seal.Entry}

/-- The interface of the recursor of a member row has one rule for each
constructor row of the member. -/
theorem staged_rule_count (counts : b.CountsRules)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    {i : Nat} (at_ : es[i]? = some e) :
    RuleCount log (Address.read b.w.traces (cell e.row.2.cur 233)) e.ctors.length := by
  have own := (sealed.rows.entry at_).1
  obtain ⟨a, out, mem, _, airId, accepted, included⟩ := Family.RecFields.row_origin b.evaluated own
  have found := counts (p := places[1]) (List.getElem_mem _) rfl mem airId accepted included own.active.live
  rw [(sealed.rows.constructors e (List.mem_of_getElem? at_)).length]
  exact found

/-- The constructor row at a position of a member gives the rule of this
constructor once, with this position and the recursor of the member. -/
theorem staged_rule_given (layout : Layout key) (seals : Family.Seal.checkInventory key = true)
    (rules : Family.RuleFields.checkInventory key = true)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es)
    {i n : Nat} (at_ : es[i]? = some e) {x : Nat × Frame} (listed : e.ctors[n]? = some x) :
    ((134, [cell r.cur 90, cell e.row.2.cur 233, cell x.2.cur 163, cell x.2.cur 166, cell x.2.cur 117,
      cell x.2.cur 368]), (-1 : F)) ∈ b.events ∧ (cell x.2.cur 163).val = n := by
  have mem := List.mem_of_getElem? at_
  obtain ⟨own, index, _⟩ := (sealed.rows.constructors e mem).row listed
  have owned := sealed.owned e mem x (List.mem_of_getElem? listed)
  obtain ⟨a, out, inside, _, airId, accepted, included⟩ := Family.RecFields.row_origin b.evaluated own
  have given := giver_gives (g := givers[0]) (List.getElem_mem _) b.evaluated rules seals layout.privacy
    inside airId accepted included own.active.live
  refine ⟨?_, index⟩
  rw [← owned.rank, ← owned.recursor]
  exact given

/-- The rule tables of a sealed block, with the premises that the proof uses. -/
theorem sealed_rules (layout : Layout key) (seals : Family.Seal.checkInventory key = true)
    (rules : Family.RuleFields.checkInventory key = true) (counts : b.CountsRules)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    FamilyRules b ids (b.familyBlock ids r es) := by
  intro m mem
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨e, at_, rfl⟩ := Family.Decoded.entry_of_member found
  refine ⟨?_, fun {n item} listed => ?_⟩
  · have address : ids.address ((b.localReader ids).slot (cell e.row.2.cur 233)) =
        Address.read b.w.traces (cell e.row.2.cur 233) := ids.address_slot _
    have size := b.staged_rule_count ids counts sealed at_
    rw [← address] at size
    rw [List.length_map, Family.Decoded.member, List.length_map]
    exact size
  · simp only [Family.Decoded.member, List.getElem?_map, Option.map_eq_some_iff] at listed
    obtain ⟨_, ⟨x, listed, rfl⟩, rfl⟩ := listed
    obtain ⟨given, index⟩ := b.staged_rule_given ids layout seals rules sealed at_ listed
    exact ⟨_, _, _, _, _, _, given, rfl, index, rfl, rfl, rfl⟩

/-- **The rule tables of a staged block.** The interface at the address of each
recursor of the block has one rule for each constructor of its member, and the
batch gives the fields of this rule once at the position of the constructor. This
holds for every assignment, with no admission history and for all multiplicities
of the rule digests. The hypotheses are those of `staged_fields`, the inventory of
the interface rules and `CountsRules`. -/
theorem staged_rules (layout : Layout key) (_setup : Setup params log) (checks : EvidenceChecks key)
    (_data : Family.DataFields.checkInventory key = true) (_recursors : Family.RecFields.Checks key)
    (rules : Family.RuleFields.checkInventory key = true) (counts : b.CountsRules)
    (_row : Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    FamilyRules b ids (b.familyBlock ids r es) :=
  b.sealed_rules ids layout checks.members.sealed rules counts sealed

end VLean.K.History.Batch

#print axioms VLean.K.History.Batch.staged_rule_count
#print axioms VLean.K.History.Batch.staged_rule_given
#print axioms VLean.K.History.Batch.sealed_rules
#print axioms VLean.K.History.Batch.staged_rules
