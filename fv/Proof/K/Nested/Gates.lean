import Proof.K.Nested.Gates.Auxiliary
import Proof.K.Nested.Gates.Scalar
import Proof.K.Nested.Gates.Seeds
import Proof.K.Derivation

/-! The seal gates of a nested public block.

A unit `NpCertified(block, first)` request of a checked batch has one header
row, the ten `NpOk` requests and the exact premises of every group. The
premises on the buses 300, 349, 371, 384, 394, 400, 414 and 415 are the
requests that the other certificate families interpret. The rows studied
here (the loops over the classes and over the auxiliary recursors, the
header row and the auxiliary records) give clauses of the relaxed
certificate: `originals`, `nested`, `recursiveFlag`, `parameters`, `seeds`,
`nestedClass`, `largeAllowed` and `auxRules`. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Gates
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Header (Row Recovers)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {before : Context} {groups : List SourceGroup}

/-- The layouts that the gates use besides the stores and the level rules. -/
structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  header : Header.checkInventory key = true
  ranks : View.checkDataRanks key = true
  tails : Judgment.Projection.checkTail key = true
  spines : Spine.checkInventory key = true
  never : Substitution.checkNever key = true

/-- What the other rule families say about the records that the gates read,
at the header row `r`. No field states a conclusion of the loops, the header
row or the auxiliary rows. -/
structure Meanings (events : List Event) (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (roles : Roles) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness)
    (ctors : Nat → List Constant) (arity : Nat → Nat) : Prop where
  members : Occur.IndMemberReads events d.slot (Arrays.readArray d traces)
  sources : SourceReads events d before groups ctors arity (cell r.cur 56) (cell r.cur 80)
  classes : ClassReads events r w
  seeds : SeedReads events (cell r.cur 56) (cell r.cur 80) roles src p w
  flags : FlagReads events (cell r.cur 56) (cell r.cur 80) p
  witness : WitnessReads d traces r w

/-- The clauses of `RelaxedCertificate` that the gates prove, in the words of
the specification. -/
structure Clauses (roles : Roles) (src : Sources before groups) (p : PublicBlock) (w : RelaxedWitness) :
    Prop extends ScalarClauses p w where
  auxRules : AuxRules before groups p
  seeds : ∀ seed ∈ ConLeche.classSeeds (relaxedCtx src p w) w.holes w.classes,
    SeedCertAt before.1 (formerBundle roles src p).stage (formerBundle roles src p).formals
      (formerBundle roles src p).view (RelaxedRows roles src p w) (relaxedCtx src p w) seed

/-- The proved clauses are the fields of the frozen certificate. -/
theorem Clauses.of_certificate {roles : Roles} {annotations : Nat → Option Nat} {src : Sources before groups}
    {p : PublicBlock} {w : RelaxedWitness} {after : Context}
    (cert : RelaxedCertificate roles annotations groups before p src w after) : Clauses roles src p w where
  originals := cert.originals
  nested := cert.nested
  recursiveFlag := cert.recursiveFlag
  parameters := cert.parameters
  nestedClass := cert.nestedClass
  largeAllowed := cert.largeAllowed
  auxRules := cert.auxRules
  seeds := cert.seeds

/-- The clauses at a header row whose gates are released. -/
theorem clauses_of_released (store : Store key params pvs heights traces events d) (checks : Checks key)
    (get : Arrays.checkGet key = true) (air : Levels.checkAir key = true)
    (reader : d.readLevels = Arrays.readLevels traces) {j : Nat} {r : Frame} {T : Header.Tables}
    (row : Row key params pvs traces events Header.hdr j r) (tables : Recovers key params pvs traces events r T)
    (gates : Released events r) (names : Nat → ConLeche.Name) (isK : Nat → Bool) {roles : Roles}
    {src : Sources before groups} {w : RelaxedWitness} {ctors : Nat → List Constant} {arity : Nat → Nat}
    (meanings : Meanings events d traces r roles src (T.publicBlock d traces r names isK) w ctors arity) :
    Clauses roles src (T.publicBlock d traces r names isK) w where
  toScalarClauses := scalarClauses_of_released store checks.rows checks.header get reader air checks.never row
    tables gates names isK meanings.witness meanings.flags
  auxRules := auxRules_of_released store checks.rows checks.header checks.ranks get reader
    ⟨Judgment.Projection.readsPiTail store checks.tails, Spine.readsSpine store checks.spines, meanings.members⟩
    row tables gates meanings.sources names isK
  seeds := seeds_of_released store.batch checks.rows gates meanings.classes meanings.seeds

variable {perm : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block} {witness : EndToEnd.Witness}
  {imports exports : EndToEnd.Digest} {trace : Trace}

/-- **The seal gates on a checked batch.** A unit `NpCertified` request gives
its header row and tables, the ten group requests, the premises of every
group at the counts of the header, and the proved clauses for the public
block of the tables. -/
theorem certified_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params perm seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (shared : Compare.checkHelpers key = true)
    (checks : Checks key) {b f : F} (sent : Sent events 408 [b, f]) :
    ∃ j r T, Row key params witness.publicValues witness.traces events Header.hdr j r ∧
      cell r.cur 56 = b ∧ cell r.cur 80 = f ∧
      Recovers key params witness.publicValues witness.traces events r T ∧
      (∀ g ∈ Gates.groups, Sent events 407 [b, f, g]) ∧ Released events r ∧
      ∀ (names : Nat → ConLeche.Name) (isK : Nat → Bool) {roles : Roles} {src : Sources before groups}
        {w : RelaxedWitness} {ctors : Nat → List Constant} {arity : Nat → Nat},
        Meanings events (Arrays.withLevels d witness.traces) witness.traces r roles src
          (T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r names isK) w ctors arity →
        Clauses roles src (T.publicBlock (Arrays.withLevels d witness.traces) witness.traces r names isK) w := by
  have helpers := Compare.helperChecks_of_test shared
  have records := batch.expressionBatch keyChecks stores
  have store : Store key params witness.publicValues witness.heights witness.traces events
      (Arrays.withLevels d witness.traces) :=
    ⟨records, expressions, arrays, Arrays.agrees records helpers.levels.air arrays d⟩
  obtain ⟨j, r, T, row, hb, hf, tables, all, gates⟩ := gates_of_certified records checks.rows checks.header sent
  exact ⟨j, r, T, row, hb, hf, tables, all, gates, fun names isK {_ _ _ _ _} meanings =>
    clauses_of_released store checks helpers.get helpers.levels.air rfl row tables gates names isK meanings⟩

end VLean.K.Nested.Gates
