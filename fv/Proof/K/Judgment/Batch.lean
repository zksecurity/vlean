import Proof.K.Judgment.Induction
import Proof.K.OpenExpr.Reading
import Proof.K.Arrays.Levels
import Proof.K.LevelHash

/-! Composition for one K evaluation in a fixed admission context. A
subsequent batch may use different local indices. The judgment exported
here is stated only in terms of its digest and the shared references. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core.Families J0 Expressions

structure Inventory (key : OracleCircuit) : Prop where
  expressions : Expressions.checkInventory key = true
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  levelHashes : LevelHash.checkInventory key = true
  closedRows : ClosedExpr.checkInventory key = true
  closedHashes : ClosedExpr.checkHashInventory key = true
  commitments : ClosedExpr.checkCommitInventory key = true
  openRows : OpenExpr.checkInventory key = true
  hashes : OpenExpr.checkHashInventory key = true
  owners : OpenExpr.checkOwnerInventory key = true
  boundary : checkBoundary key = true
  judgments : JudgmentRouting.checkInventory key = true
  ranks : Ranks.checkProviderInventory key = true
  inferRule : checkInferFromCheck key = true
  leaves : checkLeaves key = true
  equalities : Equality.checkEquality key = true

/-- Only the observations on other stores still needed by the rule
interpretation. Literal payloads are part of the closed expression reads. -/
structure StoreFacts (d : Decoders) (refs : Expressions.References) (log : Log)
    (traces : List (Option Trace)) (events : List Event) : Prop where
  agrees : d.Agrees traces events
  external : OpenExpr.ExternalReads d refs log traces events
  succ : ∀ {i x y p zero pos : F}, ((4, [i, 2, x, y, p, zero, pos]), (1 : F)) ∈ events →
    d.readLevel i = .succ (d.readLevel x)
  zero : ∀ {trace j id fields}, Stores.ReadAt traces .level trace j id fields →
    cell (frameAt trace #[] j).cur 11 = 1 → (d.readLevel id).isZero = true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event} {heights : List (Option Nat)}
  {log : Log} {d : Decoders} {refs : Expressions.References} {Γ : Context}
  {arena : Nat → Vector F 8}

/-- Derive the closed-expression reads and the universe-level observations
from the actual stores. Address and literal digests are the remaining
links between batch-local identifiers and the global references. -/
theorem storeFacts_of_batch (inv : Inventory key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log)
    (addresses : ∀ {i digest}, ((28, i :: digest), (1 : F)) ∈ events → refs.slot digest = d.slot i)
    (literal : ClosedExpr.LiteralAuthentication key params pvs traces events log
      (Arrays.withLevels d traces) refs) :
    StoreFacts (Arrays.withLevels d traces) (LevelHash.references log refs) log traces events := by
  have references := LevelHash.referenceAgreement (decoders := Arrays.withLevels d traces)
    (refs := refs) batch inv.levelHashes inv.levels rfl
    (LevelHash.arrayStore_of_batch batch inv.levels inv.arrays) replay good compress addresses
  have agrees := Arrays.agrees batch inv.levels inv.arrays d
  have den := Arrays.levels batch inv.levels
  refine ⟨agrees, ⟨?_, references.slot, references.levels⟩, ?_, ?_⟩
  · exact fun req => ClosedExpr.reads_of_request batch agrees replay good compress
      inv.closedRows inv.closedHashes inv.commitments inv.expressions references literal req
  · exact fun req => Arrays.level_succ batch inv.levels req
  · exact fun found => (den _ _ _ _ found).isZero_of_flag

/-- A hypothesis on imported entries applies only to actual import cores.
The four rank-zero rules use those prior facts in this context. -/
theorem judgments_of_batch
    (inv : Inventory key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : StoreFacts d refs log traces events)
    (imports : ImportsBacked log (Meaning Γ (readDigest log refs) log) events)
    (guards : Equality.ShapeGuards (d.reading traces) Γ events)
    (norms : Equality.LevelNorms (d.reading traces) events)
    (rules : Remaining key params pvs traces events (d.reading traces) Γ (2 ^ 28)) :
    Point.Below key params pvs traces events (d.reading traces) Γ (2 ^ 28) ∧
    ∀ e, Exported log events e → Meaning Γ (readDigest log refs) log e := by
  have operands : ReadsOperands (d.reading traces) (readDigest log refs) events :=
    OpenExpr.readsOperands batch inv.openRows inv.expressions inv.hashes inv.owners
      (OpenExpr.seeds_of_replay replay) compress store.agrees good store.external
  have routing := Routing.of_batch batch inv.judgments inv.ranks
  have leaves := batch.readsLeaves inv.expressions store.agrees store.succ
  have rows := below_of_rows inv.boundary (.of_replay replay) compress good imports operands
    (fun _ h => h) inv.inferRule routing inv.leaves leaves batch inv.judgments inv.equalities
    (batch.readsTerms inv.expressions store.agrees) guards norms rules
  exact ⟨rows, fun _ e => e.of_rows good operands routing rows⟩

end VLean.K.Judgment
