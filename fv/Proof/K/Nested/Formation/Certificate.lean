import Proof.K.Nested.Formation.Progress

/-! Interpret a nested seal. Materialize the block and its witness once,
then use the same staged declaration view for all ten gates. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Admission.Reserved (History annotations)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables} {hist : History}
  {block first : F} {ctors : Nat → List Constant} {arity : Nat → Nat}
  {refs : References} {arena : Nat → Vector F 8} {log : Log} {roots : Digest → SourceGroup}
  {digest : ConLeche.Literal → List F}

structure CertificateChecks (key : OracleCircuit) : Prop where
  formation : Checks key
  walk : WalkChecks key
  install : InstallationChecks key
  ranks : View.checkDataRanks key = true
  owner : Slot.checkOwner key = true

theorem viewInputs (checked : CertificateChecks key)
    (facts : Typing.ViewFacts key params pvs traces events d block first src p w)
    (scope : Typing.BlockScope before p)
    (source : View.SourceObservations before d events)
    (records : View.SourceTables events d before roots groups ctors)
    (data : View.SourceData events d before) :
    Tables.ViewInputs key params pvs traces events d block first src p w roots ctors where
  checked := checked.formation.members.typing.view
  owner := checked.owner
  history := facts.history
  source := records
  data := data
  definitions := ⟨source, checked.formation.members.typing.values, facts.values⟩
  selection := facts.requests.types
  unique := fun s _ => Typing.view_names_nodup scope s
  nat := facts.literals.nat
  natCtors := facts.literals.ctors
  strings := facts.literals.strings
  types := facts.literals.types

/-- History and source selection at a single certificate. These clauses
refer to the earlier declarations and the external lookups. The internal
header and its table entries are recovered from the seal. -/
structure Earlier (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (refs : References) (log : Log) (block first : F) (hist : History)
    {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) (roots : Digest → SourceGroup)
    (ctors : Nat → List Constant) (arity : Nat → Nat) : Prop where
  facts : View.BlockTables events d traces block first p w →
    Typing.BatchFacts key params pvs traces events d refs log block first src p w
  source : View.SourceObservations before d events
  records : View.SourceTables events d before roots groups ctors
  data : View.SourceData events d before
  negative : View.NegativeReads d events before first.val src.entries
  constructors : RootWalk.MaterializedCtors events d traces block first src
  formers : Select.Materialized events d traces block first src
  selected : ∀ {i u ty np nf : F}, Infer.Unit events 245 [block, first, i, u, ty, np, nf] →
    ∀ g m ctor j, View.SourceRecord before groups (d.slot i) u.val (readExpr d traces ty)
      (.ctor g m ctor j nf.val) → SourceEntry.ctor g m ctor j nf.val ∈ src.entries
  pins : View.AnnotationPins params traces events d hist first.val
  auxiliary : Gates.SourceReads events d before groups ctors arity block first

theorem certificate_of_header (checked : CertificateChecks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (identity : ∀ B, Apart.Identity events d traces B digest)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (certified : Gates.Sent events 408 [cell r.cur 56, cell r.cur 80])
    (released : Gates.Released events r) (labels : Nat → ConLeche.Name) (isK : Nat → Bool) :
    let p := H.publicBlock d traces r labels isK
    let w := T.witness H d traces r p (ClassTables.constructorDecl src.environment p)
    Labeling before p →
    Earlier key params pvs traces events d refs log (cell r.cur 56) (cell r.cur 80) hist
      src p w roots ctors arity →
    RelaxedCertificate roles (annotations hist) groups before p src w (p.published before roles) := by
  intro p w named prior
  have inv := checked.formation
  have set := Typing.setting_of_batch inv.members.judgment inv.members.typing batch store
  have scope := scope_of_header inv set row base labels isK named
  have injective := (identity (RootWalk.walkBundle roles src p)).slots
  have tests : Occur.SlotTests params events d := fun _ h => injective h
  have scans : Generator.ScanTests events d := fun _ h => injective h
  have rep := HeaderRest.witness_represents d traces r H T p
    (ClassTables.constructorDecl src.environment p)
  have header := HeaderRest.base_check inv.tables.header
  have data := Header.publicBlock_represents labels isK set.store header inv.tables.get
    set.readLevels row base rep.gtys
  have facts := prior.facts (Header.blockTables batch header row base data)
  have view := Typing.viewFacts_of_batch inv.members.judgment batch replay compress good store facts
  have views := viewInputs checked view scope prior.source prior.records prior.data
  have normal := Typing.normalized_of_batch (roles := roles) inv.members.judgment inv.members.typing
    inv.members.norm inv.members.external batch replay compress good store facts scope prior.source
  have formed := formed_of_header (roles := roles) inv batch replay compress good store prior.source
    tests scans (SlotEquality.of_injective injective) row base tables certified released labels isK
    prior.facts scope views prior.constructors prior.formers prior.negative
  have fields := SelectionTables.fields_of_formed set inv checked.walk.holes row base tables
    labels isK formed
  have chosen := selection inv checked.walk.select set row base tables data rep released scope
    prior.source view views prior.negative prior.formers normal formed
    ⟨fields.header, fields.openers, fields.cls⟩ (identity _)
  have walks := WalkTables.outside_of_header (roles := roles) (src := src) set
    (WalkTables.walkChecks_of_formation inv checked.walk.placeholders) row base tables labels isK
    prior.records.positions scope
    (Typing.infer_of_normalized set inv.members.typing view scope normal 1 (by decide))
  have walk := traversal inv checked.walk set walks chosen facts.tables normal scope (identity _)
    views prior.source prior.negative prior.formers prior.constructors prior.selected
  have installed := installed_of_header inv checked.install set row base tables released
    labels isK rep prior.pins scope views prior.selected
  exact closeCertificate inv checked.ranks set tests row base tables certified released labels isK
    rep prior.auxiliary named formed walk installed

/-- A production certificate request determines the header, the tables,
the public block and the witness. The remaining inputs describe the names
of the block and the part of the declaration history which it can read. -/
theorem certificate_of_certified (checked : CertificateChecks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (functional : Functional log) (slot : Digest → Nat)
    (certified : Gates.Sent events 408 [block, first]) :
    let d := Judgment.decoder key params events slot traces
    Judgment.StoreFacts d refs log traces events → Function.Injective d.slot →
    ∃ j r H T, Header.Row key params pvs traces events Header.hdr j r ∧
      cell r.cur 56 = block ∧ cell r.cur 80 = first ∧
      Header.Recovers key params pvs traces events r H ∧
      HeaderRest.Recovers key params pvs traces events r T ∧
      ∀ (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
        {roots : Digest → SourceGroup} {ctors : Nat → List Constant} {arity : Nat → Nat},
        let p := H.publicBlock d traces r labels isK
        let w := T.witness H d traces r p (ClassTables.constructorDecl src.environment p)
        Labeling before p →
        Earlier key params pvs traces events d refs log block first hist src p w roots ctors arity →
        RelaxedCertificate roles (annotations hist) groups before p src w
          (p.published before roles) := by
  intro d store injective
  have inv := checked.formation
  obtain ⟨j, r, H, row, rfl, rfl, base, _, released⟩ :=
    Gates.gates_of_certified batch inv.gates (HeaderRest.base_check inv.tables.header) certified
  obtain ⟨T, tables⟩ := HeaderRest.tables_of_header batch inv.tables.header row
  refine ⟨j, r, H, T, row, rfl, rfl, base, tables, ?_⟩
  intro labels isK roots ctors arity
  exact certificate_of_header checked batch replay compress good store
    (fun B => identity_of_decoder inv.members.judgment batch compress good functional slot B injective)
    row base tables certified released labels isK

end VLean.K.Nested.Formation
