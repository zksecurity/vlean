import Proof.K.Nested.Formation.Selection
import Proof.K.Nested.Formation.WalkView
import Proof.K.Nested.Formation.SelectionTables
import Proof.K.Nested.Formation.WalkTables

/-! The walks and their root use the same staged view and the same constructor
table. In particular selection on a constructor uses the certificate's actual
class rows, before any root or seed certificate has been built. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Infer (Bundle Unit readA readE)
open Select (name readL rowBundle certificateHeader)
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {block first : F}
  {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness}
  {r : Frame} {j : Nat} {H : Header.Tables} {T : HeaderRest.Tables}
  {roots : Digest → SourceGroup} {ctors : Nat → List Constant}
  {digest : ConLeche.Literal → List F}
open RootWalk (walkBundle certificateBlock)
open Judgment.Application (Store)

structure WalkChecks (key : OracleCircuit) : Prop where
  rows : Walk.checkInventory key = true
  helpers : Walk.HelperChecks key
  placeholders : WalkTables.checkPlaceholders key = true
  holes : SelectionTables.checkTargetHoles key = true
  select : SelectChecks key

theorem walkOutside (inv : Checks key) (set : Compare.Setting key params pvs heights traces events d)
    (walks : RootWalk.Outside events d traces block first (walkBundle roles src p)
      (certificateBlock roles src p w))
    (chosen : Select.Meaning events d traces block first (rowBundle roles src p)
      (certificateHeader p w) w.gen w.read)
    (tables : View.BlockTables events d traces block first p w)
    (normal : Typing.Normalized events d traces block first roles src p w)
    (lookups : WalkView.Lookups events d traces block first (walkBundle roles src p)
      (certificateBlock roles src p w).ctx (ctorAt (certificateBlock roles src p w))) :
    let K := certificateBlock roles src p w
    Walk.Outside events d traces block first (walkBundle roles src p) K.ctx (ctorAt K) K.rows where
  infer := walks.infer
  counts := fun sent => ⟨(walks.counts sent).1.symm, (walks.counts sent).2.2.1.symm⟩
  arrays := fun sent => (walks.header sent).2.2.2.2.1
  named := walkNamed src p w
  members := fun sent => walkIndex tables sent
  family := lookups.family
  ctor := lookups.ctor
  norm := fun sent => walkNorm set normal sent
  container := lookups.container
  ctorNf := fun sent stack => ctorNormalization set inv walks sent stack
  row := fun sent => Select.Meaning.relaxedRows chosen sent rfl rfl rfl rfl

theorem traversal (inv : Checks key) (checked : WalkChecks key)
    (set : Compare.Setting key params pvs heights traces events d)
    (walks : RootWalk.Outside events d traces block first (walkBundle roles src p)
      (certificateBlock roles src p w))
    (chosen : Select.Meaning events d traces block first (rowBundle roles src p)
      (certificateHeader p w) w.gen w.read)
    (tables : View.BlockTables events d traces block first p w)
    (normal : Typing.Normalized events d traces block first roles src p w)
    (scope : Typing.BlockScope before p)
    (ident : Apart.Identity events d traces (walkBundle roles src p) digest)
    (views : Tables.ViewInputs key params pvs traces events d block first src p w roots ctors)
    (observed : View.SourceObservations before d events)
    (negative : View.NegativeReads d events before first.val src.entries)
    (former : Select.Materialized events d traces block first src)
    (constructor : RootWalk.MaterializedCtors events d traces block first src)
    (selected : ∀ {i u ty np nf : F}, Unit events 245 [block, first, i, u, ty, np, nf] →
      ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
        (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries) :
    Traversal events d traces block first roles src p w := by
  have lookups := WalkView.walkView set inv.walk inv.walkRows (SlotEquality.of_injective ident.slots)
    views tables scope observed negative former constructor selected roles
  have outside := walkOutside inv set walks chosen tables normal lookups
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have store : Store key params pvs heights traces events (Arrays.withLevels d traces) :=
    same.symm ▸ set.store
  have view : RootWalk.Views events d traces block first (walkBundle roles src p)
      src.environment.find? :=
    RootWalk.views_of_family store views.checked views.owner (same.symm ▸ views.history)
      (same.symm ▸ views.source) (same.symm ▸ views.data) (same.symm ▸ former)
      (same.symm ▸ constructor) (same.symm ▸ negative) (same.symm ▸ observed)
  have steps := Walk.meaning_of_inventory store checked.helpers checked.rows outside ident
  exact RootWalk.meaning_of_inventory store inv.walk inv.walkRows ident.slots walks view
    (walkOfSteps store checked.rows steps) (RootWalk.own_of_scope scope)

end VLean.K.Nested.Formation
