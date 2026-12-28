import Proof.K.Nested.Formation.WalkView.Fields
import Proof.K.Nested.Header

/-! The declaration lookups of the walk family, buses 241, 245 and 286, on a
checked batch. `walkView` holds for every block and witness whose header and
entry rows are read by `View.BlockTables`. `walkView_of_header` takes the block
decoded from one header row, where these tables follow from the row.

The premises are those of `classSource` and `installed_of_header`: the view
inputs before the block, the chosen source list, and the scopes of the block.
No walk, class or certificate fact is assumed. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.WalkView
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Infer (Unit)
open RootWalk (walkBundle certificateBlock MaterializedCtors)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup}
  {src : Sources before groups} {roots : Digest → SourceGroup} {ctors : Nat → List Constant}

/-- The three declaration lookups of `Walk.Outside` at the walk bundle, the
positivity context and the constructor table of a public block. -/
theorem walkView (set : Compare.Setting key params pvs heights traces events d)
    (checks : RootWalk.HelperChecks key) (layout : RootWalk.checkInventory key = true)
    (slots : SlotEquality events d) {block first : F} {p : PublicBlock} {w : RelaxedWitness}
    (views : Tables.ViewInputs key params pvs traces events d block first src p w roots ctors)
    (tables : View.BlockTables events d traces block first p w) (scope : Typing.BlockScope before p)
    (observed : View.SourceObservations before d events)
    (negative : View.NegativeReads d events before first.val src.entries)
    (former : Select.Materialized events d traces block first src)
    (constructor : MaterializedCtors events d traces block first src)
    (selected : ∀ {i u ty np nf : F}, Unit events 245 [block, first, i, u, ty, np, nf] →
      ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
        (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries)
    (roles : Roles) :
    let K := certificateBlock roles src p w
    Lookups events d traces block first (walkBundle roles src p) K.ctx
      (fun n => (K.table n).getD default) := by
  intro K
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have store : Store key params pvs heights traces events (Arrays.withLevels d traces) :=
    same.symm ▸ set.store
  have view : RootWalk.Views events d traces block first (walkBundle roles src p)
      src.environment.find? :=
    RootWalk.views_of_family store views.checked views.owner (same.symm ▸ views.history)
      (same.symm ▸ views.source) (same.symm ▸ views.data) (same.symm ▸ former)
      (same.symm ▸ constructor) (same.symm ▸ negative) (same.symm ▸ observed)
  exact {
    family := family_of_request set.store set.readLevels same views former
    ctor := ctor_of_request set.store same views tables scope selected
    container := container_of_request store checks layout slots view }

/-- The same lookups at the block decoded from a header row, for every witness
with the decoded types of the generated recursors. -/
theorem walkView_of_header (set : Compare.Setting key params pvs heights traces events d)
    (checks : RootWalk.HelperChecks key) (layout : RootWalk.checkInventory key = true)
    (header : Header.checkInventory key = true) (get : Arrays.checkGet key = true)
    (slots : SlotEquality events d) {j : Nat} {r : Frame} {H : Header.Tables}
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (labels : Nat → ConLeche.Name) (isK : Nat → Bool) {w : RelaxedWitness}
    (gtys : w.gtys = H.recs.map fun x => encode
      (recursorFormals (H.publicBlock d traces r labels isK).original) (readExpr d traces x.gty))
    (roles : Roles) :
    let p := H.publicBlock d traces r labels isK
    let b := cell r.cur 56
    let f := cell r.cur 80
    let K := certificateBlock roles src p w
    Tables.ViewInputs key params pvs traces events d b f src p w roots ctors →
    Typing.BlockScope before p →
    View.SourceObservations before d events →
    View.NegativeReads d events before f.val src.entries →
    Select.Materialized events d traces b f src →
    MaterializedCtors events d traces b f src →
    (∀ {i u ty np nf : F}, Unit events 245 [b, f, i, u, ty, np, nf] →
      ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
        (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries) →
    Lookups events d traces b f (walkBundle roles src p) K.ctx
      (fun n => (K.table n).getD default) := by
  intro p b f K views scope observed negative former constructor selected
  exact walkView set checks layout slots views
    (Header.blockTables set.store.batch header row base
      (Header.publicBlock_represents labels isK set.store header get set.readLevels row base gtys))
    scope observed negative former constructor selected roles

end VLean.K.Nested.Formation.WalkView
