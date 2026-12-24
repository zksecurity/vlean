import Proof.K.Nested.Formation.Recursors
import Proof.K.Nested.Iota

/-! The projection tables and the iota checks of a certified block both
use the projections reconstructed from its ordered header entries. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Admission.Reserved (History annotations)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {src : Sources before groups}
  {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat} {hist : History}
  {H : Header.Tables} {T : HeaderRest.Tables} {roots : Digest → SourceGroup}
  {ctors : Nat → List Constant}

structure InstallationChecks (key : OracleCircuit) : Prop where
  tables : Tables.checkInventory key = true
  tableHelpers : Tables.HelperChecks key
  iota : Iota.checkInventory key = true
  iotaHelpers : Iota.HelperChecks key

structure Installed (hist : History) (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) : Prop where
  tables : ConLeche.blockTables (shape p w.sort) (shape p w.sort).members = some w.tables
  projections : ∀ t ∈ w.tables, ProjectionAt before.1 (ctorView src p) t
  iota : ∀ rc ∈ (shape p w.sort).recs, ∀ (i : Nat) rl, rc.rules[i]? = some rl →
    RulePartsAt (annotations hist)
      ((src.environment.pushDelta (ConLeche.blockConstants (shape p w.sort)) w.tables).find?)
      rc.cvR rc.mI rc.rP i { rl with fire := ConLeche.recFire (shape p w.sort) rc }

theorem projectionTables (inv : Checks key) (checked : InstallationChecks key)
    (set : Compare.Setting key params pvs heights traces events d)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (data : Header.Represents d traces r H p w)
    (rep : HeaderRest.Represents d traces r H T p w)
    (scope : Typing.BlockScope before p)
    (views : Tables.ViewInputs key params pvs traces events d (cell r.cur 56) (cell r.cur 80)
      src p w roots ctors)
    (released : Gates.Released events r) :
    ConLeche.blockTables (shape p w.sort) (shape p w.sort).members = some w.tables ∧
      ∀ t ∈ w.tables, ProjectionAt before.1 (ctorView src p) t := by
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have small : ∀ m ∈ p.original.members, ∀ x ∈ m.ctors, exprLpb x.type ≤ p.original.numUniverses := by
    intro m mem x entry
    obtain ⟨_, found⟩ := List.getElem?_of_mem mem
    obtain ⟨_, ctor⟩ := List.getElem?_of_mem entry
    exact SealMembers.ctor_bound scope.bounds found ctor
  have maps := inv.gen.helpers.maps
  have reads := HeaderRest.tableReads (d := d) (same.symm ▸ set.store) inv.tables.header
    inv.tables.take inv.tables.concat inv.tables.get inv.tables.levels inv.tables.levelParams
    maps.levelConcat maps.lsubst maps.lsubstArray maps.linst row base tables (same.symm ▸ data) small
  rw [same] at reads
  have block := Header.blockTables set.store.batch (HeaderRest.base_check inv.tables.header) row base data
  have resolve := Tables.resolveReads set.store set.readLevels views block (level := 2) (by decide)
  have levels : Occur.LevelRangeReads d traces events :=
    ⟨fun _ => congrFun set.readLevel _, fun _ => congrFun set.readLevels _⟩
  rw [rep.tables]
  exact (Tables.reads_of_store set.store checked.tables checked.tableHelpers levels block reads
    resolve w.sort).done released.tables

theorem installed_of_header (inv : Checks key) (checked : InstallationChecks key)
    (set : Compare.Setting key params pvs heights traces events d)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (released : Gates.Released events r)
    (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
    (rep : HeaderRest.Represents d traces r H T (H.publicBlock d traces r labels isK) w)
    (pins : View.AnnotationPins params traces events d hist (cell r.cur 80).val) :
    let p := H.publicBlock d traces r labels isK
    let b := cell r.cur 56
    let f := cell r.cur 80
    Typing.BlockScope before p →
    Tables.ViewInputs key params pvs traces events d b f src p w roots ctors →
    (∀ {i u ty np nf : F}, Compare.UnitRequest events 245 [b, f, i, u, ty, np, nf] →
      ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
        (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries) →
    Installed hist src p w := by
  intro p b f scope views selected
  have header := HeaderRest.base_check inv.tables.header
  have data := Header.publicBlock_represents labels isK set.store header inv.tables.get set.readLevels
    row base rep.gtys
  obtain ⟨eq, projections⟩ := projectionTables inv checked set row base tables data rep scope views released
  have inputs : Iota.Inputs key params pvs traces events d b f src p w roots ctors hist :=
    ⟨views, selected, pins, scope,
      ClassTables.recursor_bound set.store inv.tables set.readLevels labels isK row base⟩
  have block := Iota.blockReads_of_header set.store header inv.tables.get set.readLevels row base
    labels isK rep.gtys inputs w.sort w.tables
  have reads := Iota.reads_of_setting set checked.iota checked.iotaHelpers block
  have entries := Header.publicBlock_recursors labels isK set.store header inv.tables.get set.readLevels
    row base
  have count : (shape p w.sort).recs.length = (cell r.cur 124).val := by
    rw [← base.recs_length]
    simpa [shape, p] using congrArg List.length entries
  refine ⟨eq, projections, Iota.iota_of_before ?_⟩
  rw [count]
  exact reads.all released.iota

end VLean.K.Nested.Formation
