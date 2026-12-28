import Proof.K.History.Evidence.RuleImport.Chains
import Proof.K.History.Batch
import Proof.K.Slot.Kind.Package
import Proof.K.GroupedExport

/-! A rule of an imported recursor is a local rule of the producing batch.

`RecItem.Imported` gives the absolute digest of a rule at a position of the
interface of an earlier entry. The entry comes from an export row of an earlier
batch. Only a recursor row exports an interface with the header tag 70. The
interface digest has one list of blocks, so the imported rule is the rule that
the producing batch absorbed at this position, and the absorbing row is a
`RecItem.LocalItem` there. The argument uses the digests of `Route.entry`. The
relative interface of AIR 72 does not occur. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions ExportCore
open Slot.Kind (tag)
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private entry_info setup_info from Proof.K.Point.Quotient.Export

/-- An export row of a batch with this key and log computes the entry. -/
def HasProducer (key : OracleCircuit) (params : Array F) (log : Log) (e : Entry) : Prop :=
  ∃ b : Batch key params log, ∃ route a r out bus occurrence core,
    a ∈ key.circuit.airs ∧ ProviderRow route a params r out b.events bus occurrence core ∧
    e = route.entry params r

namespace RuleImport

variable {key : OracleCircuit} {params : Array F} {log : Log} {a : Air} {r : Frame}
  {out : List Event} {route : Route} {bus : Nat} {occurrence : F} {core : Digest}

/-- Only a grouped recursor row exports an interface with the tag 70. -/
private theorem grouped_of_tag (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
    (member : a ∈ key.circuit.airs) (provider : ProviderRow route a params r out b.events bus occurrence core)
    (recursor : tag log (route.entry params r).info = 70) :
    route.air ∈ [212, 213, 214, 242] ∧ GroupedExport.interfaceTag route = 70 := by
  obtain ⟨_, replay⟩ := setup.replay
  rcases cases_of_listed provider.listed with fact | single | quot | block
  · rw [Slot.Kind.fact_interface replay setup.good provider fact] at recursor
    exact absurd recursor (by decide)
  · obtain ⟨value, _, _, eq, opened⟩ :=
      Point.info_opening layout.points.theoremRow member provider single b.logged
    rw [tag, blocks_of_absorb setup.good opened] at recursor
    have recursor : value = 70 := recursor
    rw [eq] at recursor
    simp at single
    rcases single with h | h | h | h <;> rw [h] at recursor <;> exact absurd recursor (by decide)
  · obtain ⟨i, rfl⟩ := Point.Quotient.route_cases provider.listed quot
    obtain ⟨_, info⟩ := setup_info replay i
    rw [entry_info, tag, blocks_of_absorb setup.good info] at recursor
    exact absurd (show (72 : F) = 70 from recursor) (by decide)
  · have settled := GroupedExport.settled_of_functional b.evaluated layout.groupedExports
      layout.judgments.arrays layout.judgments.get member provider b.logged setup.functional
    obtain ⟨_, _, ⟨_, _, _, info⟩, _⟩ := GroupedExport.tagged_of_settled b.evaluated layout.groupedExports
      layout.judgments.arrays member provider (GroupedExport.columns_of_grouped provider.listed block)
      b.logged settled
    rw [tag, blocks_of_absorb setup.good info] at recursor
    exact ⟨block, recursor⟩

/-- A recursor route closes its interface on its own row, or it ends one of the
three chains. -/
private theorem route_ends (listed : route ∈ routes) (grouped : route.air ∈ [212, 213, 214, 242])
    (recursor : GroupedExport.interfaceTag route = 70) :
    (∃ p, GroupedExport.plan route.air route.register = some p ∧ p.closes route = true) ∨
      (∃ e, GroupedExport.Family.ending route.air route.register = some e) ∨
      (∃ e, GroupedExport.Direct.ending route.air route.register = some e) ∨
      ∃ e, GroupedExport.Nested.ending route.air route.register = some e := by
  have all : routes.all (fun route => !(decide (route.air ∈ [212, 213, 214, 242]) &&
      GroupedExport.interfaceTag route == 70) ||
      ((GroupedExport.plan route.air route.register).any (·.closes route) ||
        ((GroupedExport.Family.ending route.air route.register).isSome ||
          ((GroupedExport.Direct.ending route.air route.register).isSome ||
            (GroupedExport.Nested.ending route.air route.register).isSome)))) = true := by decide
  have own := List.all_eq_true.mp all route listed
  simpa only [decide_eq_true grouped, recursor, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.or_eq_true, Option.any_eq_true, Option.isSome_iff_exists] using own

/-- **The rules of an exported recursor.** Each rule in the interface has a row
in the batch that absorbed it, at the same position and for the slot that the
export row publishes. -/
theorem ruled_of_provider (b : Batch key params log) (layout : Layout key) (setup : Setup params log)
    (rows : checkInventory key = true) (nested : Nested.Publication.checkInventory key = true)
    (member : a ∈ key.circuit.airs) (provider : ProviderRow route a params r out b.events bus occurrence core)
    (recursor : tag log (route.entry params r).info = 70) :
    Address.read b.w.traces (cell r.cur route.occurrence) = (route.entry params r).address ∧
      Ruled log (route.entry params r).info (RuleRow key params b.events (cell r.cur route.occurrence)) := by
  obtain ⟨grouped, seventy⟩ := grouped_of_tag b layout setup member provider recursor
  refine ⟨GroupedExport.address_of_grouped b.evaluated layout.groupedExports member provider
    (GroupedExport.columns_of_grouped provider.listed grouped), ?_⟩
  have inv := layout.groupedExports
  simp only [GroupedExport.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨⟨⟨⟨⟨interfaces, direct⟩, family⟩, chains⟩, _⟩, _⟩ := inv
  rcases route_ends provider.listed grouped seventy with
    ⟨p, planned, closed⟩ | ⟨e, ended⟩ | ⟨e, ended⟩ | ⟨e, ended⟩
  · rw [GroupedExport.info_of_closes closed]
    exact ruled_of_head (GroupedExport.head_of_provider interfaces member provider planned b.logged) .done
      fun i rule at_ => by simp at at_
  · exact family_ruled b.evaluated rows family b.logged member provider ended
  · exact direct_ruled b.evaluated rows direct layout.judgments.arrays b.logged member provider ended
  · exact nested_ruled b.evaluated rows chains nested b.logged member provider ended

/-- **Transport of an imported rule.** The rule at a position of the interface
of a produced entry is a local item of the producing batch, at the same
position and for a slot with the address of the entry. -/
theorem local_of_imported (layout : Layout key) (setup : Setup params log)
    (rows : checkInventory key = true) (nested : Nested.Publication.checkInventory key = true)
    {recAddress : Digest} {index : Nat} {digest : Digest}
    (imported : RecItem.Imported log (HasProducer key params log) recAddress index digest) :
    ∃ b : Batch key params log, ∃ recursor j : F,
      Address.read b.w.traces recursor = recAddress ∧ j.val = index ∧
      RecItem.LocalItem key params b.w.traces b.events log recursor j digest := by
  obtain ⟨_, ⟨b, route, a, r, out, bus, occurrence, core, member, provider, rfl⟩, rfl,
    _, _, _, _, rules, _, _, opened, at_⟩ := imported.entry
  have recursor : tag log (route.entry params r).info = 70 := by
    rw [tag, blocks_of_absorb setup.good opened]
    rfl
  obtain ⟨address, _, _, _, rules', opened', own⟩ :=
    ruled_of_provider b layout setup rows nested member provider recursor
  have same := (blocks_of_absorb setup.good opened).symm.trans (blocks_of_absorb setup.good opened')
  simp only [List.cons.injEq] at same
  obtain ⟨_, _, _, rfl⟩ := same
  obtain ⟨j, position, item⟩ := (own index digest at_).localItem b.evaluated layout.judgments.arrays
    b.logged setup.functional
  exact ⟨b, cell r.cur route.occurrence, j, address, position, item⟩

end RuleImport
end VLean.K.History
