import Proof.K.Judgment.Grouped.Primitive
import Proof.K.Judgment.NatProduct
import Proof.K.Judgment.NatLogic
import Proof.K.Judgment.NatWords
import Proof.K.Judgment.Induction
import Proof.K.Judgment.Fact
import Proof.K.Shape
import Proof.K.NatOp
import Proof.K.OpenExpr.Reading
import Proof.K.Arrays.Levels
import Proof.K.LevelHash
import Proof.K.Address
import Proof.K.Literals
import Proof.K.Literals.Bounded
import Proof.K.Instantiation
import Proof.K.Abstraction
import Proof.K.Arrays.Get
import Proof.K.LevelNorm
import Proof.K.LevelMax
import Proof.K.LevelSubstitution

/-! Composition for one K evaluation in a fixed admission context. A
subsequent batch may use different local indices. The judgment exported
here is stated only in terms of its digest and the shared references. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core.Families J0 Expressions

structure Inventory (key : OracleCircuit) : Prop where
  literals : Literals.checkInventory key = true
  bounded : Literals.Bounded.checkInventory key = true
  literalRows : LiteralTyping.checkInventory key = true
  literalPins : LiteralTyping.checkEmptySets key = true
  arithmeticPins : Arithmetic.checkImplicit key = true
  expressions : Expressions.checkInventory key = true
  levels : Levels.checkAir key = true
  abs : Abstraction.checkInventory key = true
  inst : Instantiation.checkInventory key = true
  get : Arrays.checkGet key = true
  arrays : Arrays.checkInventory key = true
  addresses : Address.checkInventory key = true
  levelHashes : LevelHash.checkInventory key = true
  closedRows : ClosedExpr.checkInventory key = true
  closedHashes : ClosedExpr.checkHashInventory key = true
  commitments : ClosedExpr.checkCommitInventory key = true
  openRows : OpenExpr.checkInventory key = true
  hashes : OpenExpr.checkHashInventory key = true
  owners : OpenExpr.checkOwnerInventory key = true
  boundary : checkBoundary key = true
  levelFact : checkLevelFact key = true
  judgments : JudgmentRouting.checkInventory key = true
  ranks : Ranks.checkProviderInventory key = true
  inferRule : checkInferFromCheck key = true
  leaves : checkLeaves key = true
  levelMax : LevelMax.checkInventory key = true
  norm : LevelNorm.checkInventory key = true
  substitution : LevelSubstitution.checkInventory key = true
  levelEq : Arrays.Equality.checkInventory key = true
  declarations : DeclarationInventory key
  shape : Shape.checkInventory key = true
  primitives : NatOp.checkInventory key = true
  conversion : Conversion.checkInventory key = true
  normal : Normal.checkInventory key = true
  consumers : Normal.checkConsumerRanks key = true
  stuckRanks : Normal.checkStuckRanks key = true
  stuck : Stuck.checkInventory key = true
  concat : Stuck.checkConcat key = true
  spines : Spine.checkInventory key = true
  equalities : Equality.checkEquality key = true
  projection : Projection.checkInventory key = true
  constants : Constants.checkInventory key = true
  binders : Binders.checkInventory key = true
  apps : Application.checkInventory key = true
  single : Rule.checkSingle key = true
  reductions : Rule.checkReduction key = true
  delta : Delta.checkInventory key = true
  structures : StructureEq.checkInventory key = true
  iota : Iota.Checks key
  quotient : Quotient.checkInventory key = true
  strings : StringRules.checkLayouts key = true
  stringPins : StringRules.checkAxioms key = true
  grouped : Grouped.Checks key
  logic : NatLogic.checkLayout key = true
  words : NatWords.checkInventory key = true
  product : NatProduct.checkInventory key = true
  natAdd : NatAdd.checkInventory key = true
  arithmetic : Arithmetic.checkInventory key = true
  redProj : RedProj.checkInventory key = true
  lets : Rule.checkLet.matches key = true

/-- Only the observations on other stores still needed by the rule
interpretation. Literal payloads are part of the closed expression reads. -/
structure StoreFacts (d : Decoders) (refs : Expressions.References) (log : Log)
    (traces : List (Option Trace)) (events : List Event) : Prop where
  level : d.readLevel = Levels.read traces
  levels : d.readLevels = Arrays.readLevels traces
  slots : d.slot = refs.slot ∘ Address.read traces
  bounded : LiteralTyping.ReadsNatBounded d traces events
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

/-- All batches use a common assignment of declaration slots. The other
fields of the digest reader depend only on the shared log. -/
noncomputable def references (log : Log) (slot : Digest → Nat) : References where
  level := LevelHash.readLevel log
  levels := LevelHash.readLevels log
  slot := slot
  nat := Literals.natReference log
  string := Literals.stringReference log

/-- Only indices local to this batch occur in the store readers. -/
noncomputable def decoder (key : OracleCircuit) (params : Array F) (events : List Event)
    (slot : Digest → Nat) (traces : List (Option Trace)) : Decoders where
  readLevel := Levels.read traces
  readLevels := Arrays.readLevels traces
  slot := slot ∘ Address.read traces
  readNat := Literals.readNat (Literals.source key params events 9)
  readString := Literals.readString (Literals.source key params events 10)

/-- Derive the closed-expression reads and the universe-level observations
from the actual stores, including count and payload authentication for
each natural or string literal opened by a hash row. -/
theorem storeFacts_of_batch (inv : Inventory key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (slot : Digest → Nat) :
    StoreFacts (decoder key params events slot traces) (references log slot) log traces events := by
  let localRead := decoder key params events slot traces
  let globalRead := references log slot
  have addresses : ∀ {i digest}, ((28, i :: digest), (1 : F)) ∈ events →
      slot digest = localRead.slot i :=
    fun sent => congrArg slot (Address.read_address batch inv.addresses sent).symm
  have references := LevelHash.referenceAgreement (decoders := localRead)
    (refs := globalRead) batch inv.levelHashes inv.levels rfl
    (LevelHash.arrayStore_of_batch batch inv.levels inv.arrays) replay good compress addresses
  have literal : ClosedExpr.LiteralAuthentication key params pvs traces events log localRead globalRead :=
    Literals.literalAuthentication batch inv.literals inv.expressions inv.commitments
      compress good localRead globalRead
  have agrees : localRead.Agrees traces events :=
    Arrays.agrees batch inv.levels inv.arrays localRead
  have den := Arrays.levels batch inv.levels
  refine ⟨rfl, rfl, rfl, ?_, agrees, ⟨?_, references.slot, references.levels⟩, ?_, ?_⟩
  · intro id n sent eq
    obtain ⟨m, read, bound⟩ := Literals.Bounded.unit_natBounded batch inv.bounded
      inv.literals inv.expressions inv.commitments compress good localRead sent
    have same : n = m := VLean.Expr.natLit.inj (eq.symm.trans read)
    exact same.symm ▸ bound
  · exact fun req => ClosedExpr.reads_of_request batch agrees replay good compress
      inv.closedRows inv.closedHashes inv.commitments inv.expressions references literal req
  · exact fun req => Arrays.level_succ batch inv.levels req
  · exact fun found => (den _ _ _ _ found).isZero_of_flag

/-- Supply the two array operations used by substitution from this batch. -/
theorem inst_of_batch (inv : Inventory key)
    (batch : Batch key params pvs heights traces events) (agree : d.Agrees traces events) :
    Application.ReadsInst d traces events := by
  have arrays : Instantiation.ArrayReads events (Arrays.readArray d traces) :=
    ⟨fun req => (Arrays.expression_array batch inv.expressions inv.arrays agree req).1,
     fun req => (Arrays.expression_array batch inv.expressions inv.arrays agree req).2.2.1.lbr_eq⟩
  have gets : Instantiation.GetReads events (readExpr d traces) (Arrays.readArray d traces) :=
    fun req => Arrays.get batch inv.arrays inv.get req (readExpr d traces)
  intro body args depth result req
  exact Instantiation.inst_of_request batch inv.inst inv.expressions agree arrays gets req

/-- A hypothesis on imported entries applies only to actual import cores.
The rank-zero judgments and imported declaration types and values
use those prior facts in this context. A declaration needs only the
strict prefix below its own rank. Exporting arbitrary judgments requires
a history covering the full range of ranks. -/
theorem judgments_masked {limit : Nat} {allow : Nat → Bool}
    (eligible : Eligible params events d allow limit)
    (keys : KeyChecks key) (exports : ExportCore.checkInventory key = true)
    (inv : Inventory key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : StoreFacts d refs log traces events)
    (imports : ImportsBacked log (EntryMeaning (masked Γ allow) refs log) events)
    (eager : ∀ {i address}, ((28, i :: address), (1 : F)) ∈ events →
      Γ.1.eagerReduce (refs.slot address) = true → address = ExportCore.paramDigest params 912)
    (pins : LiteralTyping.Pins params refs Γ.1)
    (arithmetic : Arithmetic.Pins params refs Γ.1)
    (quotPins : Quotient.Pins params refs Γ.1)
    (mkKind : Quotient.ReadsMkKind Γ.1)
    (canonical : ∃ base, d = Literals.decoders key params events base)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events)
    (natOp : Shape.ReadsNatOp d Γ.1 events)
    (declarationReads : Stuck.RankedDeclarations Γ d events limit)
    (universes : RedProj.ReadsUniverseCount Γ.2.toDeclarations d events)
    (ctor : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
      Γ.1.kind (d.slot i) = .ctorSlot → kind = 5)
    (kinds : Equality.SlotKinds Γ.1 d events)
    (recursors : Iota.RankedRules Γ d traces events limit)
    (locals : LocalTypes key params pvs traces events d Γ log limit)
    (values : Delta.LocalValues key params pvs traces events d Γ limit)
    (operators : Grouped.ReadsPrimitive d Γ.1 events) :
    Point.Below key params pvs traces events (d.reading traces) (masked Γ allow) limit ∧
    (2 ^ 28 ≤ limit →
      ∀ {i digest}, ((120, i :: digest), (1 : F)) ∈ events →
        Backed log (EntryMeaning (masked Γ allow) refs log) digest) := by
  have operands : ReadsOperands (d.reading traces) (readDigest log refs) events :=
    OpenExpr.readsOperands batch inv.openRows inv.expressions inv.hashes inv.owners
      (OpenExpr.seeds_of_replay replay) compress store.agrees good store.external
  have routing := Routing.of_batch batch inv.judgments inv.ranks
  have leaves := batch.readsLeaves inv.expressions store.agrees store.succ
  have localStore : Application.Store key params pvs heights traces events d :=
    ⟨batch, inv.expressions, inv.arrays, store.agrees⟩
  have inst : Application.ReadsInst d traces events := inst_of_batch inv batch store.agrees
  have same : Arrays.withLevels d traces = d := by
    unfold Arrays.withLevels
    rw [← store.level, ← store.levels]
  have maxes : LevelNorm.Maxes traces events :=
    fun sent => LevelMax.readsLMaxS (d := Arrays.withLevels d traces) batch inv.levels inv.levelMax rfl sent
  have imaxes : LevelNorm.IMaxes traces events :=
    LevelMax.readsLIMaxS_withLevels batch inv.levels inv.levelMax d
  have levelInst : Constants.ReadsLInstS d traces events := by
    have op : Constants.ReadsLInstS (Arrays.withLevels d traces) traces events :=
      LevelSubstitution.readsLInstS (d := d) (same.symm ▸ localStore)
        inv.substitution maxes imaxes
    rwa [same] at op
  have arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel := by
    rw [store.level, store.levels]
    exact fun _ => rfl
  have imax : Binders.ReadsLIMaxS d events :=
    LevelMax.readsLIMaxS batch inv.levels inv.levelMax store.level
  have norms : Equality.LevelNorms (d.reading traces) events := by
    intro u n sent
    change Core.LNorm (d.readLevel u) (d.readLevel n)
    rw [store.level]
    exact LevelNorm.levelNorms batch inv.levels inv.arrays inv.get inv.norm maxes imaxes sent
  have pinned : Application.ReadsEagerAddress params d refs (masked Γ allow).1 events :=
    ⟨store.external.address, eager⟩
  have guards : Equality.ShapeGuards (d.reading traces) (masked Γ allow) events :=
    Shape.shapeGuards (Γ := masked Γ allow) localStore inv.shape (Spine.readsSpine localStore inv.spines)
      ⟨natOp.natOpClass, natOp.eliminator⟩
  have declarations : Constants.ReadsConstType key params pvs traces events d (masked Γ allow) limit :=
    readsConstType_of_local inv.declarations batch replay compress good imports
      store.external store.slots locals
  have valueReads := readsConstValue_of_local inv.declarations batch replay compress good
    imports store.external store.slots ⟨values.localDef⟩
  have literalReads := LiteralTyping.Reads.of_pins store.external.address pins types store.bounded
  have wordReads : Arithmetic.Helpers d traces events := by
    obtain ⟨base, rfl⟩ := canonical
    have chain := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inv.natAdd).1).2
    have digit : NatLogic.ReadsDigit (Literals.decoders key params events base) traces events :=
      NatWords.unit_digit batch inv.literals inv.expressions inv.commitments compress good
    exact ⟨⟨NatProduct.product_of_decoders localStore inv.product inv.literals inv.commitments compress good,
        NatProduct.power_of_decoders localStore inv.product inv.literals inv.commitments compress good⟩,
      NatLogic.readsLogic localStore inv.logic inv.literals digit,
      NatLogic.readsShift localStore inv.logic inv.literals digit, digit,
      NatWords.unit_add localStore chain inv.literals inv.commitments compress good,
      NatWords.unit_words batch inv.words inv.literals inv.expressions inv.commitments compress good⟩
  have arithReads : Arithmetic.Reads params d Γ.1 traces events :=
    ⟨wordReads, store.bounded, literalReads.ctors,
      .of_reference store.external.address arithmetic.boolTrue,
      .of_reference store.external.address arithmetic.boolFalse,
      fun h => .of_reference store.external.address (arithmetic.operator h)⟩
  have decls : Stuck.RankedDeclarations (masked Γ allow) d events limit :=
    { declarationReads with kind := declarationReads.kind }
  have tables : Iota.RankedRules (masked Γ allow) d traces events limit :=
    { recursors with ctorOf := recursors.ctorOf }
  have literalFacts : StringRules.ReadsLiterals d traces events := by
    obtain ⟨base, rfl⟩ := canonical
    exact StringRules.readsLiterals localStore inv.literals inv.commitments compress good
  have stringRows := StringRules.Group.of_masked (Γ := Γ) routing localStore arrays inv.levels
    store.level inv.constants literalReads inv.spines inv.get inv.concat decls universes levelInst
    declarations inst inv.projection inv.levelEq norms inv.strings inv.iota.piTail inv.iota.predicates
    literalFacts (LiteralTyping.ReadsPin.of_reference store.external.address pins.char) tables
    inv.stringPins inv.declarations.types eligible
  have rows := below_of_rows (Γ := Γ) (allow := allow) inv.boundary (.of_replay replay) compress good imports operands
    (fun _ h => h.judgment) inv.inferRule routing inv.leaves leaves inv.judgments
    inv.apps inv.single inv.reductions inv.lets inv.binders localStore inst
    (Abstraction.readsAbs localStore inv.abs) imax pinned replay
    inv.equalities (batch.readsTerms inv.expressions store.agrees) guards norms
    inv.levelEq arrays kinds inv.conversion inv.normal inv.consumers inv.stuckRanks
    inv.stuck inv.concat inv.ranks decls inv.redProj inv.get universes
    ctor inv.spines inv.levels store.level
    store.levels
    inv.projection inv.constants inv.literalRows
    literalReads levelInst declarations
    inv.delta ⟨natOp.natOpClass, natOp.eliminator⟩ valueReads inv.natAdd inv.literals inv.bounded inv.commitments
    canonical inv.arithmetic arithReads
    inv.quotient (Quotient.ReadsPins.of_reference store.external.address
      quotPins.mkAddr quotPins.lift quotPins.ind) mkKind inv.structures inv.iota tables
      stringRows eligible inv.literalPins inv.arithmeticPins inv.declarations.types inv.grouped
      operators
  exact ⟨rows, fun full {_ _} sent => backed_of_judgment_export keys inv.boundary inv.levelFact exports
    batch replay compress good (fun _ e => e.of_rows good operands routing (rows.mono full)) sent⟩

/-- At the full set of implicit addresses we recover the original interpretation. -/
theorem judgments_of_batch {limit : Nat}
    (keys : KeyChecks key) (exports : ExportCore.checkInventory key = true)
    (inv : Inventory key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (store : StoreFacts d refs log traces events)
    (imports : ImportsBacked log (EntryMeaning Γ refs log) events)
    (eager : ∀ {i address}, ((28, i :: address), (1 : F)) ∈ events →
      Γ.1.eagerReduce (refs.slot address) = true → address = ExportCore.paramDigest params 912)
    (pins : LiteralTyping.Pins params refs Γ.1)
    (arithmetic : Arithmetic.Pins params refs Γ.1)
    (quotPins : Quotient.Pins params refs Γ.1)
    (mkKind : Quotient.ReadsMkKind Γ.1)
    (canonical : ∃ base, d = Literals.decoders key params events base)
    (types : LiteralTyping.ReadsSlotType Γ.1 d traces events)
    (natOp : Shape.ReadsNatOp d Γ.1 events)
    (declarationReads : Stuck.RankedDeclarations Γ d events limit)
    (universes : RedProj.ReadsUniverseCount Γ.2.toDeclarations d events)
    (ctor : ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
      Γ.1.kind (d.slot i) = .ctorSlot → kind = 5)
    (kinds : Equality.SlotKinds Γ.1 d events)
    (recursors : Iota.RankedRules Γ d traces events limit)
    (locals : LocalTypes key params pvs traces events d Γ log limit)
    (values : Delta.LocalValues key params pvs traces events d Γ limit)
    (operators : Grouped.ReadsPrimitive d Γ.1 events) :
    Point.Below key params pvs traces events (d.reading traces) Γ limit ∧
    (2 ^ 28 ≤ limit →
      ∀ {i digest}, ((120, i :: digest), (1 : F)) ∈ events →
        Backed log (EntryMeaning Γ refs log) digest) :=
  judgments_masked (Γ := Γ) (Eligible.all params events d limit) keys exports inv batch replay
    compress good store imports eager pins arithmetic quotPins mkKind canonical types natOp
    declarationReads universes ctor kinds recursors locals values operators

end VLean.K.Judgment
