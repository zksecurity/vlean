import Proof.K.Nested.Formation.Containers
import Proof.K.Nested.Formation.Members
import Proof.K.Nested.Formation.Block
import Proof.K.Nested.Formation.ClassTables

/-! The member checks, class reader, generator and recursor checker use
one public block and one witness decoded from the two sets of header tables.
In particular the generated recursor types and equations come from the
generator requests of this certificate, at its own elimination universe. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {refs : References} {log : Log} {arena : Nat → Vector F 8}
  {block first : F} {before : Context} {groups : List SourceGroup} {roles : Roles}
  {src : Sources before groups} {p : PublicBlock} {w : RelaxedWitness} {r : Frame} {j : Nat}
  {H : Header.Tables} {T : HeaderRest.Tables}

structure Checks (key : OracleCircuit) : Prop where
  members : SealMembers.Inventories key
  tables : ClassTables.Checks key
  levelChecks : HeaderRest.LevelChecks key
  gates : Gates.checkInventory key = true
  never : Substitution.checkNever key = true
  walk : RootWalk.HelperChecks key
  walkRows : RootWalk.checkInventory key = true
  classes : Classes.checkInventory key = true
  helpers : Classes.HelperChecks key
  gen : Generator.Checks key
  recursor : Recursor.checkInventory key = true
  recHelpers : Recursor.HelperChecks key

structure Formed (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (block first : F) (roles : Roles) (src : Sources before groups)
    (p : PublicBlock) (w : RelaxedWitness) : Prop where
  members : SealMembers.MemberClauses roles src p w
  flags : Gates.FlagReads events block first p
  scalars : Gates.ScalarClauses p w
  classes : Classes.ClassesMeaning roles src p w w.classes
  generator : Generator.Interprets events d traces block first (input src p w)
  generated : pubGenWithData (ConLeche.mkFEnv src.environment) (shape p w.sort) w.params w.read
    w.data = some w.gen
  agree : w.classes.map stripM = w.gen.cls.map stripM
  entries : Recursor.EntryReads events d traces block first p w
  recursors : Recursor.RecursorClauses roles src p w

theorem formed_of_header (inv : Checks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (source : View.SourceObservations before d events)
    (tests : Occur.SlotTests params events d) (scans : Generator.ScanTests events d)
    (slots : SlotEquality events d)
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (tables : HeaderRest.Recovers key params pvs traces events r T)
    (certified : Gates.Sent events 408 [cell r.cur 56, cell r.cur 80])
    (released : Gates.Released events r) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    {roots : Digest → SourceGroup} {ctors : Nat → List Constant} :
    let p := H.publicBlock d traces r names isK
    let w := T.witness H d traces r p (ClassTables.constructorDecl src.environment p)
    let b := cell r.cur 56
    let f := cell r.cur 80
    (View.BlockTables events d traces b f p w →
      Typing.BatchFacts key params pvs traces events d refs log b f src p w) →
    Typing.BlockScope before p →
    Tables.ViewInputs key params pvs traces events d b f src p w roots ctors →
    RootWalk.MaterializedCtors events d traces b f src →
    Select.Materialized events d traces b f src →
    View.NegativeReads d events before f.val src.entries →
    Formed events d traces b f roles src p w := by
  intro p w b f prior scope views included former negative
  have fields : RootWalk.checkFields key = true := by
    have checked := inv.walkRows
    simp only [RootWalk.checkInventory, Bool.and_eq_true] at checked
    simp only [checked]
  let decl := ClassTables.constructorDecl src.environment p
  have header := HeaderRest.base_check inv.tables.header
  have set := Typing.setting_of_batch inv.members.judgment inv.members.typing batch store
  have sourceReads := classSource set inv.walk inv.walkRows slots views source negative former included roles
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have rep := HeaderRest.witness_represents d traces r H T p decl
  have data := Header.publicBlock_represents names isK set.store header inv.tables.get set.readLevels
    row base rep.gtys
  have facts := prior (Header.blockTables batch header row base data)
  have view := Typing.viewFacts_of_batch inv.members.judgment batch replay compress good store facts
  have normal := Typing.normalized_of_batch (roles := roles) inv.members.judgment inv.members.typing
    inv.members.norm inv.members.external batch replay compress good store facts scope source
  have entry := SealMembers.entryReads_of_header set inv.members.typing inv.members.header row base
    names isK (w := w) rep.sort rep.params
  have reads := memberReads (roles := roles) inv.members batch replay compress good store facts scope
    source tests entry inv.walk fields
  have members := reads.closed (closed_of_certified batch inv.gates certified)
  have scalar := Gates.scalarClauses_of_released set.store inv.gates header inv.tables.get
    set.readLevels inv.tables.levels inv.never row base released names isK (witnessReads rep set.readLevel)
    (flagReads reads)
  obtain ⟨m, inside⟩ := List.exists_mem_of_ne_nil _ scalar.originals
  obtain ⟨_, opened⟩ := members.opened _ (List.mem_map_of_mem inside)
  have classData := ClassTables.classData_of_request set inv.members.typing inv.tables inv.classes
    inv.helpers tests row base tables names isK released.classes view scope normal sourceReads ⟨_, _, opened⟩
  have results := classResults set inv.members.typing view scope normal inv.classes inv.helpers tests classData
  have cls := classes_of_request results classData released.classes
  have literals := ClassLiterals.of_tables (roles := roles) cls.classCount cls.classes
  have entries := HeaderRest.entryReads names isK set.store inv.tables.header inv.tables.take
    inv.tables.concat inv.tables.get inv.levelChecks inv.tables.levelParams set.readLevels set.readLevel
    row base tables rep
  have genTables := generatorTables src set.store inv.tables.header inv.tables.take inv.tables.concat
    inv.tables.get inv.tables.levels set.readLevel set.readLevels row tables decl data
  have classReads := generatorClassReads set inv.classes genTables classData results views included
  have levels := HeaderRest.header_levels set.store inv.tables.header inv.tables.take inv.tables.concat
    inv.tables.levels inv.tables.levelParams row
  have matchesBlock := matches_of_header (src := src) data rep levels scope same
    (names := names) (isK := isK) rfl
  have gs : Judgment.Application.Store key params pvs heights traces events (Arrays.withLevels d traces) :=
    same.symm ▸ set.store
  have helper := Generator.helpers_of_tests (d := d) gs inv.gen.helpers tests
    (N := (input src p w).names) rfl
  have blockReads := Generator.blockReads_of_header gs header inv.tables.get helper row base matchesBlock
  have gen : Generator.Interprets events d traces b f (input src p w) :=
    Generator.interprets_of_setting ⟨gs, inv.gen.generator, inv.tables.levels, scans, helper,
      ⟨blockReads, classReads⟩⟩
  have cols := columns_of_header (src := src) batch inv.tables.levels inv.tables.header row
    set.readLevel decl data
  have generated := cols.generated gen released.gen
  have genReads := cols.generatorReads (d := d) gen (fun i => by rw [same]) set.readLevels
  exact ⟨members, flagReads reads, scalar, cls, gen, generated, cols.agree, entries,
    Recursor.recursorClauses_of_batch inv.members.judgment inv.members.typing inv.recHelpers
      inv.recursor batch replay compress good store facts scope inv.members.norm inv.members.external
      source entries genReads header literals generated cols.agree released.recs⟩

/-- One certified key supplies both ordered tables, the ten gates and
the formation clauses for the witness reconstructed at this key. -/
theorem formed_of_certified (inv : Checks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : Judgment.StoreFacts d refs log traces events)
    (source : View.SourceObservations before d events)
    (tests : Occur.SlotTests params events d) (scans : Generator.ScanTests events d)
    (slots : SlotEquality events d)
    (certified : Gates.Sent events 408 [block, first]) :
    ∃ j r H T, Header.Row key params pvs traces events Header.hdr j r ∧
      cell r.cur 56 = block ∧ cell r.cur 80 = first ∧
      Header.Recovers key params pvs traces events r H ∧
      HeaderRest.Recovers key params pvs traces events r T ∧ Gates.Released events r ∧
      ∀ (names : Nat → ConLeche.Name) (isK : Nat → Bool)
        {roots : Digest → SourceGroup} {ctors : Nat → List Constant},
        let p := H.publicBlock d traces r names isK
        let w := T.witness H d traces r p (ClassTables.constructorDecl src.environment p)
        (View.BlockTables events d traces block first p w →
          Typing.BatchFacts key params pvs traces events d refs log block first src p w) →
        Typing.BlockScope before p →
        Tables.ViewInputs key params pvs traces events d block first src p w roots ctors →
        RootWalk.MaterializedCtors events d traces block first src →
        Select.Materialized events d traces block first src →
        View.NegativeReads d events before first.val src.entries →
        Formed events d traces block first roles src p w := by
  obtain ⟨j, r, H, row, rfl, rfl, base, _, released⟩ :=
    Gates.gates_of_certified batch inv.gates (HeaderRest.base_check inv.tables.header) certified
  obtain ⟨T, tables⟩ := HeaderRest.tables_of_header batch inv.tables.header row
  refine ⟨j, r, H, T, row, rfl, rfl, base, tables, released, ?_⟩
  intro names isK roots ctors
  exact formed_of_header inv batch replay compress good store source tests scans slots row base tables
    certified released names isK

end VLean.K.Nested.Formation
