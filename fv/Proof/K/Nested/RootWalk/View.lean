import Proof.K.Nested.RootWalk.Premises
import Proof.K.Nested.Select.View

/-! The declaration lookups `Views` of the container rules follow from the
View family at the source list of the public block. The remaining premises are
those of that family: the history before the block, its declaration tables and
the chosen source list. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Infer (Bundle Unit)
open Select (name)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {before : Context} {groups : List SourceGroup}
  {src : Sources before groups} {B : Bundle}

/-- An entry of the source list, from its lookup by name. -/
theorem source_entry {i : Nat} {ci : ConLeche.ConstantInfo}
    (found : src.environment.find? (indexNames.constant i) = some ci) :
    ∃ e ∈ src.entries, e.record = ci ∧ e.index = i := by
  have named : ci.name = indexNames.constant i := by
    have hit := List.find?_some
      (p := fun x : ConLeche.ConstantInfo => x.name == indexNames.constant i) found
    exact beq_iff_eq.mp hit
  obtain ⟨e, among, record⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  refine ⟨e, among, record, ?_⟩
  have name : e.record.name = indexNames.constant e.index := by cases e <;> rfl
  rw [record, named] at name
  exact (ConLeche.Name.num.inj name).2.symm

/-- The constructor records which `NpViewCtor` reconstructs are in the source
list. -/
def MaterializedCtors (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (src : Sources before groups) : Prop :=
  ∀ {lvl i u ty np nf parent : F}, Unit events 242 [block, first, lvl, i, u, ty, np, nf, parent] →
    ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
      (.ctor g m ctor j nf.val) → g.numParams = np.val → m.former.index = d.slot parent →
      (SourceEntry.ctor g m ctor j nf.val).record ∈ src.environment.consts

theorem views_of_family
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : View.checkInventory key = true) (owner : Slot.checkOwner key = true)
    (history : View.Prefix key params pvs traces events (Arrays.withLevels d traces) before first.val)
    {tables : J0.Digest → SourceGroup} {ctors : Nat → List Constant}
    (table : View.SourceTables events (Arrays.withLevels d traces) before tables groups ctors)
    (data : View.SourceData events (Arrays.withLevels d traces) before)
    (inductives : Select.Materialized events (Arrays.withLevels d traces) traces block first src)
    (constructors : MaterializedCtors events (Arrays.withLevels d traces) traces block first src)
    (negative : View.NegativeReads (Arrays.withLevels d traces) events before first.val src.entries)
    (observed : View.SourceObservations before (Arrays.withLevels d traces) events) :
    Views events d traces block first B src.environment.find? := by
  constructor
  · intro i u ty np ni all cs sent
    obtain ⟨_, g, m, entry, npEq, niEq, allEq, csEq⟩ :=
      View.viewInd_of_request store checked history table data rfl sent
    have found := View.find_viewRecord (View.source_names_nodup src)
      (inductives sent g m entry npEq niEq allEq csEq)
    have slot : m.former.index = d.slot i := entry.2.1
    refine ⟨_, _, (congrArg (fun j => src.environment.find? (indexNames.constant j)) slot).symm.trans
      found, npEq, ?_⟩
    rw [readN, Replace.readNames, csEq, List.map_map]
    rfl
  · intro i u ty np nf parent sent
    obtain ⟨_, decoded⟩ := View.viewCtor_of_request store checked history table data owner sent
    exact ⟨_, _, View.sourceCtor_lookup (d := Arrays.withLevels d traces) decoded
      (constructors sent), rfl⟩
  · intro i sent cv np nf parent found
    obtain ⟨e, mem, record, slot⟩ := source_entry found
    refine View.viewNot_of_request store checked negative observed sent e mem slot ?_ (src.valid e mem)
    cases e <;> first | rfl | cases record

end VLean.K.Nested.RootWalk
