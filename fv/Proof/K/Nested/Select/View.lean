import Proof.K.Nested.Select.Premises
import Proof.K.Nested.Typing.Leaves
import Proof.K.Nested.View.Negative

/-! The declaration lookups `Views` of the alias rules follow from the View
family when the view of the bundle is the constructor view of the public
block. The remaining premises are those of that family: the history before the
block, its declaration tables and the chosen source list. -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl Expressions Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Infer (Unit)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {before : Context} {groups : List SourceGroup}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}

/-- An entry of the constructor view which is not a type-only entry is the
record of a source entry. -/
theorem source_of_find {i : Nat} {ci : ConLeche.ConstantInfo}
    (found : (View.introView src p w 2).find? (indexNames.constant i) = some ci)
    (kind : ∀ cv, ci ≠ .thmInfo cv) : ∃ e ∈ src.entries, e.record = ci ∧ e.index = i := by
  have named : ci.name = indexNames.constant i := by
    have hit := List.find?_some (p := fun x : ConLeche.ConstantInfo => x.name == indexNames.constant i) found
    exact beq_iff_eq.mp hit
  rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with mem | mem
  · obtain ⟨e, among, record⟩ := List.mem_map.mp mem
    refine ⟨e, among, record, ?_⟩
    have name : e.record.name = indexNames.constant e.index := by cases e <;> rfl
    rw [record, named] at name
    exact (ConLeche.Name.num.inj name).2.symm
  · obtain ⟨x, _, record⟩ := List.mem_map.mp mem
    exact absurd record.symm (kind _)

/-- The lookups in the source list for the family requests of the batch: the
record which `NpViewInd` reconstructs is in the list. -/
def Materialized (events : List Event) (d : Decoders) (traces : List (Option Trace)) (block first : F)
    (src : Sources before groups) : Prop :=
  ∀ {lvl i u ty np ni all cs : F}, Unit events 241 [block, first, lvl, i, u, ty, np, ni, all, cs] →
    ∀ g m, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty) (.former g m) →
      g.numParams = np.val → m.numIndices = ni.val →
      Arrays.readArray d traces all = g.members.map (fun x => .const x.former.index []) →
      Arrays.readArray d traces cs = m.ctors.map (fun x => .const x.index []) →
      (SourceEntry.former g m).record ∈ src.environment.consts

theorem views_of_family (store : Store key params pvs heights traces events d)
    (checked : View.checkInventory key = true) (ranks : Judgment.Delta.checkValueProviders key = true)
    (reader : d.readLevels = Arrays.readLevels traces)
    (facts : Typing.ViewFacts key params pvs traces events d block first src p w)
    (scope : Typing.BlockScope before p)
    {tables : J0.Digest → SourceGroup} {ctors : Nat → List Constant}
    (table : View.SourceTables events d before tables groups ctors)
    (data : View.SourceData events d before)
    (materialized : Materialized events d traces block first src)
    (negative : View.NegativeReads d events before first.val src.entries)
    (observed : View.SourceObservations before d events) :
    Views events d traces block first (View.introView src p w 2) := by
  have declared {n : ConLeche.Name} {ci : ConLeche.ConstantInfo}
      (found : (View.introView src p w 2).find? n = some ci) : Typing.Declared ci :=
    Typing.view_declared scope (fun h => absurd h (by decide)) (List.mem_of_find?_eq_some found)
  have bounded {n : ConLeche.Name} {ci : ConLeche.ConstantInfo} {ty : F}
      (found : (View.introView src p w 2).find? n = some ci)
      (type : ci.toConstantVal.type = encode ci.toConstantVal.levelParams (readExpr d traces ty)) :
      Core.exprLpb (readExpr d traces ty) ≤ ci.toConstantVal.levelParams.length :=
    Typing.bounded_of_defined (declared found).named (type ▸ (declared found).covered)
  constructor
  · intro lvl i u ty value sent _
    obtain ⟨cv, hint, found, arity, type, _⟩ := Typing.viewDefn_at store checked ranks reader facts 2 sent
    exact ⟨cv, hint, found, arity, type, arity ▸ bounded found type⟩
  · intro lvl i u ty np ni all cs sent _
    obtain ⟨_, decoded⟩ := View.viewInd_of_request store checked facts.history table data reader sent
    obtain ⟨caps, found, _⟩ := View.sourceInd_lookup decoded (materialized sent)
    have here := Typing.lookup_at (p := p) (w := w) (lvl := 0) (s := 2) (by decide) (by decide) found
    exact ⟨_, caps, here, Typing.formals_length _, rfl,
      (bounded here rfl).trans_eq (Typing.formals_length _)⟩
  · intro i sent cv value hint found
    obtain ⟨e, mem, record, slot⟩ := source_of_find found (fun _ h => by cases h)
    refine View.viewNot_of_request store checked negative observed sent e mem slot ?_ (src.valid e mem)
    cases e <;> first | rfl | cases record
  · intro i sent cv caps found
    obtain ⟨e, mem, record, slot⟩ := source_of_find found (fun _ h => by cases h)
    refine View.viewNot_of_request store checked negative observed sent e mem slot ?_ (src.valid e mem)
    cases e <;> first | rfl | cases record

end VLean.K.Nested.Select
