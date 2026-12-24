import Proof.K.Nested.View.Annotations
import Proof.K.Nested.View.Block
import Proof.K.Nested.View.Check
import Proof.K.Nested.View.DataRanks
import Proof.K.Nested.View.Literal
import Proof.K.Nested.View.Negative
import Proof.K.Nested.View.Selection
import Proof.K.Nested.View.Setup

/-! Interpretation of the View providers in the nested public certificate.

The results concern unit lookups in a balanced, checked K batch. The
declaration history and the tables opened by the certificate header and
entry rows enter at their particular read sites. Source record construction
and selection of the finite source list are separate: a type-only provider
supplies the type of the selected entry, whether or not that entry is a
theorem record. -/

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup}

/-- Source-list coverage is required at the level-zero Any requests of this
certificate. Type functionality is only required at covered slots. -/
structure SourceSelection (events : List Event) (d : Decoders)
    (b first : F) (src : Sources before groups) : Prop where
  covered : ∀ {i u ty}, ((240, [b, first, 0, i, u, ty]), (1 : F)) ∈ events →
    ∃ e ∈ src.entries, e.index = d.slot i
  typeUnique : ∀ e ∈ src.entries, ∀ {u t q},
    before.1.constType e.index u t q → e.arity = u ∧ e.type = t

private theorem typeOfSource {b first i u ty : F} {src : Sources before groups}
    (selection : SourceSelection events d b first src)
    (sent : ((240, [b, first, 0, i, u, ty]), (1 : F)) ∈ events)
    {entry : SourceEntry}
    (valid : SourceRecord before groups (d.slot i) u.val (readExpr d traces ty) entry) :
    ViewType src.environment (d.slot i) u.val (readExpr d traces ty) := by
  obtain ⟨selected, mem, slot⟩ := selection.covered sent
  obtain ⟨⟨q, type⟩, _, _⟩ := valid.1
  rw [valid.2.1, valid.2.2.1, valid.2.2.2, ← slot] at type
  obtain ⟨arity, raw⟩ := selection.typeUnique selected mem type
  simpa only [slot, arity, raw] using (sourceRecord_type mem)

theorem viewAny_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true)
    {b first level i u ty : F} {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}
    (history : Prefix key params pvs traces events d before first.val)
    {roots : J0.Digest → SourceGroup} {ctors : Nat → List Constant}
    (source : SourceTables events d before roots groups ctors) (data : SourceData events d before)
    (definitions : DefinitionReads key params pvs traces events d before first.val)
    (owner : Slot.checkOwner key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (selection : SourceSelection events d b first src)
    (tables : BlockTables events d traces b first p w)
    (unique : ∀ s ∈ [1,2,3], ((introView src p w s).consts.map (·.name)).Nodup)
    (sent : ((240, [b, first, level, i, u, ty]), (1 : F)) ∈ events) :
    level.val < 4 ∧ ViewType (introView src p w level.val) (d.slot i) u.val (readExpr d traces ty) := by
  obtain ⟨row, among, r, live, msg⟩ :=
    viewProvider store.batch checked (rows := bus240) (by simp [buses]) (by decide) sent
  simp only [bus240, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [srcThm, srcIndAny, srcCtorAny, srcAliasAny, srcDefnAny, blkFormer, blkCtor, genRec,
      member, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
    refine ⟨by decide, ?_⟩
  · have entry := srcThm_of_live store live history groups
    exact typeOfSource selection sent ⟨entry, rfl, rfl, rfl⟩
  · have selected : Active params events srcInd r := ⟨live.live, live.zero, live.send, live.bound⟩
    obtain ⟨_, _, entry, _⟩ := srcInd_of_live store checked selected history source data reader
    exact typeOfSource selection sent entry
  · have selected : Active params events srcCtor r := ⟨live.live, live.zero, live.send, live.bound⟩
    obtain ⟨_, _, _, _, entry, _⟩ := srcCtor_of_live store selected history source data owner
    exact typeOfSource selection sent entry
  · have selected : Active params events srcAlias r := ⟨live.live, live.zero, live.send, live.bound⟩
    rcases srcAlias_of_live store selected history definitions reader groups with
      ⟨_, _, _, type, _, entry⟩ | entry
    · exact typeOfSource selection sent ⟨entry, rfl, rfl, type.symm⟩
    · exact typeOfSource selection sent ⟨entry, rfl, rfl, rfl⟩
  · have selected : Active params events srcDefn r := ⟨live.live, live.zero, live.send, live.bound⟩
    exact typeOfSource selection sent ⟨srcDefn_of_live store selected history definitions groups, rfl, rfl, rfl⟩
  · exact blkFormer_of_live live tables (unique 1 (by decide))
  · exact blkCtor_of_live live tables (unique 2 (by decide))
  · exact genRec_of_live live tables (unique 3 (by decide))

/-- The selected row introduces the record at its advertised level. Every
later certificate view resolves the same record with the same type. -/
theorem viewType_later {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}
    {s later i u : Nat} {ty : VLean.Expr} (le : s ≤ later) (bound : later < 4)
    (lookup : ViewType (introView src p w s) i u ty) :
    ViewType (introView src p w later) i u ty := by
  obtain ⟨ci, found, len, type⟩ := lookup
  exact ⟨ci, view_lookup_later src p w le bound found, len, type⟩

/-- A nonempty source list and unit source request satisfy the selection
interface, with a genuine published type in the prefix. This exercises
the semantic premises independently of production trace construction. -/
theorem sourceSelection_satisfiable (d : Decoders) :
    ∃ (before : Context) (src : Sources before []),
      SourceSelection [((240, [2,3,0,1,0,4]), (1 : F))] d 2 3 src ∧
      ViewType src.environment (d.slot 1) 0 (.sort .zero) := by
  let idx := d.slot 1
  let before := Core.Admission.publish Core.Admission.empty idx 0 (.sort .zero) none .axiomSlot
    0 false false none none
  let e : SourceEntry := .typeOnly idx 0 (.sort .zero)
  let src : Sources before [] :=
    { entries := [e]
      distinct := by simp
      valid := by
        intro entry mem
        have same := List.mem_singleton.mp mem
        subst entry
        refine ⟨⟨0, .inr ⟨rfl, rfl, rfl⟩⟩, ?_, trivial⟩
        change Syntax 0 (.sort .zero)
        exact ⟨rfl, rfl, Nat.le_refl 0⟩
      complete := by
        intro entry mem g m same
        have eq := List.mem_singleton.mp mem
        subst entry
        contradiction }
  refine ⟨before, src, ⟨?_, ?_⟩, sourceRecord_type (src := src) (e := e) (by simp [src])⟩
  · intro i u ty sent
    have fields := congrArg (fun e : Event => e.1.2[3]?) (List.mem_singleton.mp sent)
    change some i = some (1 : F) at fields
    rw [Option.some.inj fields]
    exact ⟨e, by simp [src], rfl⟩
  · intro x mem u t q typed
    have same := List.mem_singleton.mp mem
    subst x
    rcases typed with invalid | ⟨_, arity, ty⟩
    · exact invalid.elim
    · exact ⟨arity.symm, ty.symm⟩

end VLean.K.Nested.View
