import Proof.K.Nested.Formation.Steps
import Proof.K.Nested.Select

/-! Selection takes place in the constructor view. Its comparison and
inference queries use the same normalized stages as the member checks. -/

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

structure SelectChecks (key : OracleCircuit) : Prop where
  rows : Select.checkInventory key = true
  apart : Apart.checkInventory key = true
  helpers : Select.HelperChecks key

theorem identity_of_decoder (inv : Judgment.Inventory key)
    (batch : Batch key params pvs heights traces events) {log : Log}
    (compress : UnitCompressLogged log events) (good : ¬Bad log) (functional : Functional log)
    (slot : Digest → Nat) (B : Bundle)
    (injective : Function.Injective (Judgment.decoder key params events slot traces).slot) :
    Apart.Identity events (Judgment.decoder key params events slot traces) traces B
      (LiteralHash.digest log) :=
  ⟨injective, LiteralHash.reads_of_batch batch inv.expressions inv.closedRows inv.commitments
    inv.literals compress good functional slot B.names⟩

structure SelectTables (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (B : Bundle) (H : Apart.Header) : Prop where
  /-- `NpHdrA`, bus 223. -/
  header : ∀ {ps holes tHoles phs chs idLv shLv recLv elim names recs apps : F},
    Unit events 223 [block, first, ps, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names,
      recs, apps] →
    readA B d traces ps = H.pfvs ∧
      readA B d traces tHoles = ConLeche.targetHoles H.formerTys H.pfvs.length ∧
      Replace.readNames B.names (Arrays.withLevels d traces) traces names = H.shape.memberNames ∧
      readL B traces shLv = H.shape.lps.map .param
  openers : .bvar 0 ∉ H.pfvs
  /-- `NpCls`, bus 232. -/
  cls : ∀ {i ind lvls ds nPc nIdx mem nCtors formerTy : F},
    Unit events 232 [block, first, i, ind, lvls, ds, nPc, nIdx, mem, nCtors, formerTy] →
    ∃ M, H.classes[i.val]? = some M ∧ M.ind = name d ind ∧ readL B traces lvls = M.lvls ∧
      readA B d traces ds = M.ds ∧ M.nPc = nPc.val ∧ M.ctors.length = nCtors.val ∧ M.pfvs = H.pfvs

theorem selectOutside (set : Compare.Setting key params pvs heights traces events d)
    (checks : Typing.Checks key)
    (facts : Typing.ViewFacts key params pvs traces events d block first src p w)
    (scope : Typing.BlockScope before p)
    (source : View.SourceObservations before d events)
    (normal : Typing.Normalized events d traces block first roles src p w)
    (tables : SelectTables events d traces block first (rowBundle roles src p) (certificateHeader p w)) :
    Select.Outside events d traces block first (rowBundle roles src p) (certificateHeader p w) := by
  have stages := Typing.normal_stages (roles := roles) set checks facts scope source
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  refine ⟨Typing.infer_of_normalized set checks facts scope normal 2 (by decide), tables.header,
    tables.openers, tables.cls, ?_, ?_, ?_, ?_⟩
  · intro slot sent
    obtain ⟨⟨u, t, q, type⟩, ind⟩ := stages.family sent
    exact ⟨u, t, q, type, ind⟩
  · intro e sent
    rw [readE, same]
    exact (Normal.Reads.bundle normal 2).nonProof sent
  · intro e sent
    rw [readE, same]
    exact Normal.Reads.endsSort_one normal sent
  · intro x y sent
    rw [readE, same]
    have checked := checks.compare
    simp only [Compare.checkInventory, Compare.buses, List.all_cons, List.all_nil,
      Bool.and_eq_true] at checked
    exact Compare.npLS_of_request set checked.2.2.2.1
      (Apart.bundle_levels_injective (rowBundle roles src p)) sent

theorem selection (inv : Checks key) (checked : SelectChecks key)
    (set : Compare.Setting key params pvs heights traces events d)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (data : Header.Represents d traces r H p w)
    (rep : HeaderRest.Represents d traces r H T p w)
    (released : Gates.Released events r) (scope : Typing.BlockScope before p)
    (source : View.SourceObservations before d events)
    (facts : Typing.ViewFacts key params pvs traces events d (cell r.cur 56) (cell r.cur 80) src p w)
    (views : Tables.ViewInputs key params pvs traces events d (cell r.cur 56) (cell r.cur 80)
      src p w roots ctors)
    (negative : View.NegativeReads d events before (cell r.cur 80).val src.entries)
    (former : Select.Materialized events d traces (cell r.cur 56) (cell r.cur 80) src)
    (normal : Typing.Normalized events d traces (cell r.cur 56) (cell r.cur 80) roles src p w)
    (formed : Formed events d traces (cell r.cur 56) (cell r.cur 80) roles src p w)
    (reads : SelectTables events d traces (cell r.cur 56) (cell r.cur 80)
      (rowBundle roles src p) (certificateHeader p w))
    (ident : Apart.Identity events d traces (rowBundle roles src p) digest) :
    Select.Meaning events d traces (cell r.cur 56) (cell r.cur 80)
      (rowBundle roles src p) (certificateHeader p w) w.gen w.read := by
  have outside := selectOutside set inv.members.typing facts scope source normal reads
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have seen := Select.views_of_family set.store views.checked inv.members.typing.values
    set.readLevels facts scope views.source views.data former negative source
  have rows := selectionRows set inv.tables.header row base tables data rep formed released
  have sizes := counts set.store.batch inv.tables.header row tables data rep formed released
  have literal := ClassLiterals.of_tables (roles := roles) formed.classes.classCount formed.classes.classes
  have gen := Select.generator_of_classes scope.distinct literal formed.generated formed.agree sizes.kinds
  exact Select.meaning_of_inventory (same.symm ▸ set.store) checked.helpers checked.rows
    checked.apart outside (same.symm ▸ seen) rows gen rfl ident

end VLean.K.Nested.Formation
