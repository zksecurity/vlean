import Proof.K.Nested.Tables.External
import Proof.K.Derivation

/-! Interpretation of the `tables` providers in the nested public certificate.

A unit NpTablesDone request in a checked production K batch gives the
certificate's `tables` and `projections` clauses. The header family's entries
and the view family's history enter as `View.BlockTables`, `TableReads` and
`ViewInputs`; none of them states a projection rule or a scope condition. -/

set_option autoImplicit false
namespace VLean.K.Nested.Tables
open Swirl Expressions Core Core.Families Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (Names)
open Judgment.Application (Store)
open Shift (readTerm readTerms)

/-- The conclusions of the seven buses at one certificate key. -/
structure Reads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) (rows : TableRows) (source : Core.Environment)
    (view : ConLeche.Env) (sort : ConLeche.Level) : Prop where
  tables : ∀ {t i : F}, ((395, [b, first, t, i]), (1 : F)) ∈ events →
    TablesFrom p rows sort t.val i.val
  bodies : ∀ {owner vs count i rest tb : F},
    ((396, [b, first, owner, vs, count, i, rest, tb]), (1 : F)) ∈ events →
    i.val + count.val = rows.fields tb.val ∧
    ConLeche.structProjBodiesGo (indexNames.constant (d.slot owner))
        (readTerms (blockNames p.original.large) d traces vs) count.val i.val
        (readTerm (blockNames p.original.large) d traces rest) =
      some (((List.range (rows.fields tb.val)).drop i.val).map (rows.bodyTerm p tb.val))
  proj : ∀ {tb : F}, ((397, [b, first, tb]), (1 : F)) ∈ events →
    ProjectionAt source view (rows.table p tb.val)
  body : ∀ {tb i : F}, ((398, [b, first, tb, i]), (1 : F)) ∈ events →
    ∀ j < i.val, BodyScoped source view p (rows.bodyTerm p tb.val j)
  resolve : ∀ (names : Names), names.constant = indexNames.constant → ∀ {e : F},
    ((399, [b, first, 2, e]), (1 : F)) ∈ events → ResolvesAt source view (readTerm names d traces e)
  done : ((400, [b, first]), (1 : F)) ∈ events →
    ConLeche.blockTables (shape p sort) (shape p sort).members = some (rows.tables p) ∧
      ∀ t ∈ rows.tables p, ProjectionAt source view t
  all : ∀ {tb : F}, ((401, [b, first, tb]), (1 : F)) ∈ events →
    ∀ t < tb.val, ProjectionAt source view (rows.table p t)

theorem reads_of_store {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : TableRows}
    {source : Core.Environment} {view : ConLeche.Env}
    (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (levels : Occur.LevelRangeReads d traces events)
    (block : View.BlockTables events d traces b first p w)
    (reads : TableReads events d traces b first p rows)
    (resolve : ResolveReads events d b first source view 2) (sort : ConLeche.Level) :
    Reads events d traces b first p rows source view sort where
  tables := npTables_of_request store checked helpers block reads sort
  bodies := npProjBodies_of_request store checked helpers reads
  proj := npProj_of_request store checked helpers levels block reads resolve
  body := npProjBody_of_request store checked helpers levels block reads resolve
  resolve names constants _ := npRes_of_request store checked names constants (level := 2) resolve
  done := npTablesDone_of_request store checked helpers levels block reads resolve sort
  all := npProjAll_of_request store checked helpers levels block reads resolve

variable {key : OracleCircuit} {params : Array F} {events : List Event} {d : Decoders}
  {perm : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
  {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : TableRows}

/-- All seven interpretations on a checked production batch, with the levels
and arrays read from its stores and resolution at the constructor view. -/
theorem reads_of_checked_batch {before : Context} {groups : List SourceGroup}
    {src : Sources before groups} {roots : J0.Digest → SourceGroup} {ctors : Nat → List Constant}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (inputs : ViewInputs key params witness.publicValues witness.traces events
      (Arrays.withLevels d witness.traces) b first src p w roots ctors)
    (block : View.BlockTables events (Arrays.withLevels d witness.traces) witness.traces b first p w)
    (reads : TableReads events (Arrays.withLevels d witness.traces) witness.traces b first p rows)
    (sort : ConLeche.Level) :
    Reads events (Arrays.withLevels d witness.traces) witness.traces b first p rows before.1
      (ctorView src p) sort :=
  let exprBatch := batch.expressionBatch keyChecks stores
  let store : Store key params witness.publicValues witness.heights witness.traces events
      (Arrays.withLevels d witness.traces) :=
    ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch helpers.levels arrays d⟩
  reads_of_store store checked helpers ⟨fun _ => rfl, fun _ => rfl⟩ block reads
    (resolveReads store rfl inputs block (level := 2) (by decide)) sort

/-- The certificate's `tables` and `projections` clauses, for a witness which
records the tables of the header entries. -/
theorem certificateTables_of_checked_batch {before : Context} {groups : List SourceGroup}
    {src : Sources before groups} {roots : J0.Digest → SourceGroup} {ctors : Nat → List Constant}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (inputs : ViewInputs key params witness.publicValues witness.traces events
      (Arrays.withLevels d witness.traces) b first src p w roots ctors)
    (block : View.BlockTables events (Arrays.withLevels d witness.traces) witness.traces b first p w)
    (reads : TableReads events (Arrays.withLevels d witness.traces) witness.traces b first p rows)
    (recorded : w.tables = rows.tables p)
    (sent : ((400, [b, first]), (1 : F)) ∈ events) :
    ConLeche.blockTables (shape p w.sort) (shape p w.sort).members = some w.tables ∧
      ∀ t ∈ w.tables, ProjectionAt before.1 (ctorView src p) t := by
  rw [recorded]
  exact (reads_of_checked_batch keyChecks batch stores expressions arrays checked helpers inputs
    block reads w.sort).done sent

private theorem readExpr_empty (d : Decoders) (id : F) : readExpr d [] id = .bvar 0 := by
  rw [readExpr]
  have none : rowAt [] id = none := by
    unfold rowAt
    rw [dite_eq_right]
    rintro ⟨a, trace, j, arity, fields, found, _⟩
    have := found.traceAt
    simp at this
  rw [none]

/-- The header, table and view premises hold together on requests for a
one-constructor block with one table and one body, and the former's view
entry. Literal requests are not exercised here. -/
theorem lookups_satisfiable (d : Decoders) :
    ∃ (events : List Event) (p : PublicBlock) (w : RelaxedWitness) (rows : TableRows)
      (source : Core.Environment) (view : ConLeche.Env),
      View.BlockTables events d [] 2 3 p w ∧ TableReads events d [] 2 3 p rows ∧
      ResolveReads events d 2 3 source view 2 ∧ EntriesUnique events 2 3 ∧
      (∀ bus ∈ [222, 226, 227, 236, 237, 240], ∃ message, ((bus, message), (1 : F)) ∈ events) ∧
      rows.count = 1 ∧ rows.fields 0 = 1 := by
  let former : Constant := ⟨d.slot 1, .anonymous, .bvar 0⟩
  let ctor : Constructor := { index := d.slot 5, name := .anonymous, type := .bvar 0, numFields := 1, rhs := .bvar 0 }
  let p : PublicBlock := ⟨⟨0, 0, [⟨former, 0, [ctor], former, false⟩], false, false⟩, []⟩
  let w : RelaxedWitness :=
    { sort := .zero, params := [], holes := [], read := default, classes := []
      gen := ⟨0, [], [], [], [], [], .zero, []⟩, tables := [], data := [], gtys := [], gens := [] }
  let rows : TableRows := ⟨1, fun _ => 0, fun _ => d.slot 5, fun _ => 1, fun _ _ => .bvar 0⟩
  let view : ConLeche.Env := ⟨[typedEntry [] former], []⟩
  refine ⟨[((222, [2,3,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0]), 1), ((226, [2,3,0,1,0,1,4,4]), 1),
    ((227, [2,3,0,0,5,1,4,4]), 1), ((236, [2,3,0,0,5,1]), 1), ((237, [2,3,0,0,7]), 1),
    ((240, [2,3,1,1,0,4]), 1)], p, w, rows, Core.Admission.empty.1, view, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · constructor
    · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      simp at sent
      obtain ⟨-, rfl, rfl, rfl, -⟩ := sent
      exact ⟨rfl, rfl, rfl⟩
    · intro i slot ni nc ty typer sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, rfl, rfl, rfl, rfl, (readExpr_empty d 4).symm⟩
    · intro i j id nf ty typer sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, ctor, rfl, rfl, rfl, rfl, (readExpr_empty d 4).symm⟩
    · intro i id ni tgt nr ty cls gty sent
      simp at sent
  · constructor
    · intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
      simp at sent
      obtain ⟨-, -, -, -, rfl, -, -, -, -, -, -, rfl, -⟩ := sent
      exact ⟨rfl, rfl⟩
    · intro i j id nf ty typer m x sent atMember atCtor
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sent
      cases Option.some.inj atMember
      cases Option.some.inj atCtor
      rw [readTerm, readExpr_empty]
      rfl
    · intro tb member x nf sent
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨rfl, rfl, rfl⟩
    · intro tb i body _
      exact (readExpr_empty d body).symm
  · constructor
    · intro lvl slot arity ty sent _
      simp at sent
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
      exact ⟨_, View.find_viewRecord (env := view) (by simp [view]) (ci := typedEntry [] former) (by simp [view])⟩
    · intro slot sent
      simp at sent
    · intro slot sent
      simp at sent
  · constructor
    · intro pre post pre' post' nt nt' len len' sent sent'
      simp at sent sent'
      have at11 := congrArg (·[11]?) sent
      have at11' := congrArg (·[11]?) sent'
      simp [len, len'] at at11 at11'
      exact at11.trans at11'.symm
    · intro tb member x nf member' x' nf' sent sent'
      simp at sent sent'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sent
      obtain ⟨-, rfl, rfl, rfl⟩ := sent'
      exact ⟨rfl, rfl, rfl⟩
    · intro tb i body body' sent sent'
      simp at sent sent'
      exact sent.2.2.trans sent'.2.2.symm
  · simp

end VLean.K.Nested.Tables
