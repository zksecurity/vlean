import Proof.K.Nested.SealMembers
import Proof.K.Nested.Gates
import Proof.K.Nested.RootWalk.Fields
import Proof.K.Nested.Formation.Generation

/-! The seal's two member loops use the same scalar header, parameter array,
field judgments and recursion flag as the other certificate checks. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {refs : References} {log : Log} {arena : Nat → Vector F 8}
  {block first : F} {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables}

theorem closed_of_certified (batch : Batch key params pvs heights traces events)
    (checked : Gates.checkInventory key = true)
    (certified : Gates.Sent events 408 [block, first]) : SealMembers.Closed events block first := by
  have sent := Gates.groups_of_certified batch checked certified
  have one := Gates.requests_of_group batch checked (sent 1 (by decide))
  have two := Gates.requests_of_group batch checked (sent 2 (by decide))
  simp (decide := true) only [false_and, true_and, false_or, or_false] at one two
  obtain ⟨r, rfl, rfl, read, members⟩ := one
  obtain ⟨s, b, f, other, ctors, flag⟩ := two
  refine ⟨⟨_, cell r.cur 108, ?_, members⟩, ⟨_, _, ?_, ctors, flag⟩⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, read⟩
  · rw [← b, ← f]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, other⟩

theorem flagReads (reads : SealMembers.Reads events block first roles src p w) :
    Gates.FlagReads events block first p := by
  intro t n flag sent
  rw [reads.flag sent]
  have changeBit (b : Bool) : (Occur.bit b != 0) = b := by cases b <;> decide
  rw [changeBit, SealMembers.mentionsFrom]
  cases p.original.members[t.val]? <;> rfl

theorem fieldReads (set : Compare.Setting key params pvs heights traces events d)
    (checks : Typing.Checks key) (facts : Typing.ViewFacts key params pvs traces events d block first src p w)
    (scope : Typing.BlockScope before p)
    (normal : Typing.Normalized events d traces block first roles src p w)
    (helpers : RootWalk.HelperChecks key) (fields : RootWalk.checkFields key = true) :
    SealMembers.FieldReads events d traces block first before.1 p.original.large (formerBundle roles src p) := by
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have infer := Typing.infer_of_normalized set checks facts scope normal 1 (by decide)
  intro prop elim s np fvs idx sent l fv found
  have field := RootWalk.npFields_of_request (d := d) (same.symm ▸ set.store)
    helpers fields infer sent (prop := prop) (elim := elim) rfl rfl (l := l) (Nat.zero_le l) (fv := fv)
  simp only [Infer.readA, same] at field
  rw [set.readLevel]
  exact field found

theorem memberReads (inv : SealMembers.Inventories key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (facts : Typing.BatchFacts key params pvs traces events d refs log block first src p w)
    (scope : Typing.BlockScope before p) (source : View.SourceObservations before d events)
    (tests : Occur.SlotTests params events d)
    (entries : SealMembers.EntryReads events d traces block first p w)
    (helpers : RootWalk.HelperChecks key) (fields : RootWalk.checkFields key = true) :
    SealMembers.Reads events block first roles src p w := by
  have set := Typing.setting_of_batch inv.judgment inv.typing batch store
  have view := Typing.viewFacts_of_batch inv.judgment batch replay compress good store facts
  have normal := Typing.normalized_of_batch (roles := roles) inv.judgment inv.typing inv.norm inv.external
    batch replay compress good store facts scope source
  exact SealMembers.reads_of_batch inv batch replay compress good store facts scope source tests entries
    (fieldReads set inv.typing view scope normal helpers fields)

theorem witnessReads (rep : HeaderRest.Represents d traces r H T p w)
    (reader : d.readLevel = K.Levels.read traces) : Gates.WitnessReads d traces r w :=
  ⟨⟨_, rep.params⟩, ⟨_, HeaderRest.levelNames_injective p.original.large, by rw [rep.sort, reader]⟩⟩

end VLean.K.Nested.Formation
