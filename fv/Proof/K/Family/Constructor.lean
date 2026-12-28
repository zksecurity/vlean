import Proof.K.Family.Constructor.Forms

/-! One `family-ctor` row of a checked batch gives the constructor relation of
the staged family rule, docs/rules.md §9.3: `MutualConstructor`, and for a
block of one member `RecursiveConstructor` and `IndexedConstructor`.

The row fixes the constructor's telescope, result indices, minor premise and
right-hand side. The field sorts and the recursive fields come from the folds
that it requests, the equation from its rule check, and the member from the
`adm-family` row that provides its context. The premises that remain are in
`Premises`. The enclosing block supplies them:

* the block that the family key describes, with the universe count of its
  recursors and the index counts of its members;
* the meaning of the judgments, up to rank `ready` in the context of the
  formers, and below the row's rank in the context with all entries;
* the annotation map at the constants of opened domains;
* that a field among the result indices occurs there under its own identifier,
  used only when the row's erasability bit is zero. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructor
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open Judgment.Application (Store)
open Judgment.Normal (Active add_val const_read)
open Family.Recursive (Keyed CountsUniverses CountsIndices readsTarget)
open Nested.Occur (SlotTests bit)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub

/-- The checks of the exported key that the constructor row relies on. -/
structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  tele : Tele.checkInventory key = true
  fields : Fields.checkInventory key = true
  recursive : Recursive.checkInventory key = true
  predicates : Levels.Predicates.checkInventory key = true
  levelParams : Nested.HeaderRest.checkLevelParams key = true
  apps : Judgment.Quotient.checkApps key = true
  grouped : Judgment.Grouped.checkApps key = true
  helpers : Direct.checkHelpers key = true
  reverse : Nested.ArrayOps.checkReverse key = true
  equations : Direct.checkEquations key = true
  judgments : Judgment.Inventory key

/-- The checks that are not part of the judgment inventory. -/
def checkAll (key : OracleCircuit) : Bool :=
  checkInventory key && Tele.checkInventory key && Fields.checkInventory key &&
    Recursive.checkInventory key && Levels.Predicates.checkInventory key &&
    Nested.HeaderRest.checkLevelParams key && Judgment.Quotient.checkApps key &&
    Judgment.Grouped.checkApps key && Direct.checkHelpers key &&
    Nested.ArrayOps.checkReverse key && Direct.checkEquations key

theorem Checks.of_all {key : OracleCircuit} (inv : Judgment.Inventory key)
    (all : checkAll key = true) : Checks key := by
  simp only [checkAll, Bool.and_eq_true, and_assoc] at all
  obtain ⟨rows, tele, fields, recursive, predicates, levelParams, apps, grouped, helpers, reverse,
    equations⟩ := all
  exact ⟨rows, tele, fields, recursive, predicates, levelParams, apps, grouped, helpers, reverse,
    equations, inv⟩

theorem Checks.fold {key : OracleCircuit} (checks : Checks key) : Recursive.Checks key where
  rows := checks.recursive
  members := (Tele.Checks.of_judgments checks.judgments checks.tele).parts.2.2.2.2
  levelParams := checks.levelParams
  spine := checks.judgments.spines
  abstraction := checks.judgments.abs
  concat := checks.judgments.concat
  apps := checks.apps
  get := checks.judgments.get
  expressions := checks.judgments.expressions
  levels := checks.judgments.levels
  arrays := checks.judgments.arrays
  judgments := checks.judgments.judgments
  ranks := checks.judgments.ranks

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {ΓF ΓR : Context} {b : Block}
  {annotations : Nat → Option Nat}

/-- What the enclosing block supplies for one constructor row. -/
structure Premises (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (annotations : Nat → Option Nat) (ΓF ΓR : Context) (b : Block) (r : Frame) : Prop where
  keyed : Keyed d traces b (cell r.cur 31) (cell r.cur 338) (cell r.cur 409)
  universes : CountsUniverses d events b
  targets : CountsIndices events b (cell r.cur 31) (cell r.cur 338) (cell r.cur 279)
    (cell r.cur 409) (cell r.cur 286) (cell r.cur 259)
  indices : ∀ m, b.members[(cell r.cur 148).val]? = some m → (cell r.cur 266).val = m.numIndices
  formers : Point.Below key params pvs traces events (d.reading traces) ΓF
    ((cell r.cur 317).val + 1)
  staged : Point.Below key params pvs traces events (d.reading traces) ΓR (cell r.cur 424).val
  annotated : Annotated params traces events d annotations (cell r.cur 317).val
  visible : cell r.cur 110 = 0 → Fields.Visible d traces (cell r.cur 113) (cell r.cur 361)

/-- The shared parts of a block layout that the row's context names. -/
structure Shares (d : Decoders) (traces : List (Option Trace)) (r : Frame) (L : MutualLayout) :
    Prop where
  params : L.params = Arrays.readArray d traces (cell r.cur 279)
  prefixVars : L.prefixVars = Arrays.readArray d traces (cell r.cur 286)
  motives : L.motives = Arrays.readArray d traces (cell r.cur 259)
  blockLevel : L.blockLevel = d.readLevel (cell r.cur 199)

/-- Where the row's constructor stands: entry `j` of the member's constructors
and right-hand sides, and entry `offset + j` of the block's minor premises. -/
structure Placed (d : Decoders) (traces : List (Option Trace)) (r : Frame) (ctor : Constructor)
    (cl : MutualConstructorLayout) : Prop where
  constructor : ∃ us, (Arrays.readArray d traces (cell r.cur 96))[(cell r.cur 163).val]? =
    some (.const ctor.index us)
  rhs : (Arrays.readArray d traces (cell r.cur 402))[(cell r.cur 163).val]? = some ctor.rhs
  minor : (Arrays.readArray d traces (cell r.cur 243))[
      (cell r.cur 269).val + (cell r.cur 163).val]? =
    some cl.minor

theorem placed_of_row (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (live : Active params events ctorRow r)
    {ctor : Constructor} (declares : Declares d traces r ctor) (sorts : List Level)
    (walked : List VLean.Expr) : Placed d traces r ctor (layout d traces r sorts walked) := by
  have entry := const_read store (live.expr (start := 87) (by decide))
    (live.column (rhs := k 3) (by decide))
  have slot : cell r.cur 89 = cell r.cur 166 := live.column (rhs := c 166) (by decide)
  have ctorAt := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get
    (live.request (message := [c 96, c 163, c 87]) (by decide)) (readExpr d traces))
  have rhsAt := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get
    (live.request (message := [c 402, c 163, c 368]) (by decide)) (readExpr d traces))
  have minorAt := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get
    (live.request (message := [c 243, c 163 +ₑ c 269, c 209]) (by decide)) (readExpr d traces))
  simp only [total] at ctorAt rhsAt minorAt
  simp only [Nat.reduceAdd, slot] at entry
  rw [entry, ← declares.index] at ctorAt
  rw [← declares.rhs] at rhsAt
  rw [add_val (live.natBound (by decide)) (live.natBound (by decide)), Nat.add_comm,
    minor_read store live sorts walked] at minorAt
  exact ⟨⟨_, ctorAt⟩, rhsAt, minorAt⟩

section Batch

variable {arena : Nat → Vector F 8} {log : Log} {valid : Entry → Prop} {slot : Digest → Nat}

/-- The readings of the row's requests hold in every checked batch. -/
theorem Support.of_batch (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log)
    (tests : SlotTests params events (Judgment.decoder key params events slot traces)) :
    Support key params pvs heights traces events
      (Judgment.decoder key params events slot traces) := by
  have inv := checks.judgments
  have agrees : (Judgment.decoder key params events slot traces).Agrees traces events :=
    Arrays.agrees batch inv.levels inv.arrays (Judgment.decoder key params events slot traces)
  have store : Store key params pvs heights traces events
      (Judgment.decoder key params events slot traces) :=
    ⟨batch, inv.expressions, inv.arrays, agrees⟩
  have tele := Tele.Checks.of_judgments inv checks.tele
  exact {
    store
    routing := .of_batch batch inv.judgments inv.ranks
    inst := Judgment.Projection.readsLInst store (Bool.and_eq_true_iff.mp inv.projection).2
      inv.levels rfl fun _ => rfl
    helpers := checks.fold.helpers store tests
    tele := .of_batch tele batch agrees (Nested.View.annotationNegatives_of_replay replay) tests
    telescopes := tele.parts.1
    recursive := checks.recursive
    fields := (Fields.Checks.of_inventory inv checks.fields checks.predicates).fields }

/-- `family-ctor`: a live row states the constructor relation of the member at
its position, for every constructor `ctor` that has the row's slot, type, field
count and right-hand side. The row's two bits are the flags of the layout. -/
theorem built_of_batch (checks : Checks key) (hashes : LevelHash.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ e, valid e → Fields.LevelMeaning log e)
    (tests : SlotTests params events (Judgment.decoder key params events slot traces))
    (live : Active params events ctorRow r) :
    let d := Judgment.decoder key params events slot traces
    Premises key params pvs traces events d annotations ΓF ΓR b r →
    ∀ {ctor : Constructor}, Declares d traces r ctor →
    ∃ m sorts walked, b.members[(cell r.cur 148).val]? = some m ∧
      (Arrays.readArray d traces (cell r.cur 259))[(cell r.cur 148).val]? =
        some (readExpr d traces (cell r.cur 250)) ∧
      cell r.cur 110 = Fields.flag (layout d traces r sorts walked).erasable ∧
      cell r.cur 160 = bit (layout d traces r sorts walked).recursive ∧
      Placed d traces r ctor (layout d traces r sorts walked) ∧
      Built annotations ΓF ΓR b (Arrays.readArray d traces (cell r.cur 279))
        (Arrays.readArray d traces (cell r.cur 286)) (Arrays.readArray d traces (cell r.cur 259))
        (d.readLevel (cell r.cur 199)) m (readExpr d traces (cell r.cur 250)) ctor
        (layout d traces r sorts walked) := by
  intro d premises ctor declares
  have inv := checks.judgments
  have sup : Support key params pvs heights traces events d := .of_batch checks batch replay tests
  have store := sup.store
  have levels := premises.keyed.levels
  obtain ⟨m, described⟩ := describes_of_context store rfl checks.rows inv.get inv.levels
    checks.levelParams live premises.keyed premises.universes premises.indices
  -- the field sorts, premise [2]
  have fieldRequest := live.request (bus := 66)
    (message := [c 31, c 113, c 103, c 361, c 199, c 110, c 456]) (by decide)
  have fieldRank := le_ready live (child := 456) (low := 472) (by decide)
    (Fields.fields_bound batch sup.fields fieldRequest)
  obtain ⟨-, sorts, all, erasable, fieldSorts⟩ := Fields.fieldSorts_of_batch
    (Fields.Checks.of_inventory inv checks.fields checks.predicates) hashes batch slot replay
    compress
    good prior sound fieldRequest (premises.formers.mono (fieldRank.trans (Nat.le_succ _)))
    premises.visible
  -- the recursive fields, premise [4]
  have foldRequest := live.request (bus := 69)
    (message := [c 31, c 338, c 279, c 409, c 286, c 259, c 292 +ₑ c 462, c 113, c 103, c 141, c 62,
      c 345, c 160, c 465]) (by decide)
  have foldRank := le_ready live (child := 465) (low := 476) (by decide)
    (Recursive.fold_rank batch checks.recursive foldRequest)
  obtain ⟨walked, v, recursive, fold, separated⟩ := Recursive.folds_of_request
    (annotations := annotations) (Γ := ΓF) store sup.helpers sup.routing checks.recursive
    premises.keyed
    (readsTarget store rfl checks.recursive inv.get checks.apps inv.levels checks.levelParams
      premises.keyed premises.universes premises.targets)
    (Recursive.ReadsTelescope.mono (readsTelescope sup premises.formers premises.annotated)
      (foldRank.trans (Nat.le_succ _)))
    (premises.formers.mono (foldRank.trans (Nat.le_succ _))) foldRequest
  simp only [total] at erasable fieldSorts recursive fold separated
  have separation := separated.separation
    (sup.helpers.order (live.request (message := [c 113, c 292]) (by decide)))
    (Recursive.clearLocals_of_gate live store sup.helpers.clear (locals := 345) (xs := 361)
      (product := 459) (gate := 460) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [minDepth_of_row store live] at fold
  have erasableEq : decide (cell r.cur 110 = 1) = all := by rw [erasable]; cases all <;> decide
  have recursiveEq : decide (cell r.cur 160 = 1) = v := by rw [recursive]; cases v <;> decide
  refine ⟨m, sorts, walked, described.member, described.motive, ?_, ?_,
    placed_of_row store inv.get live declares sorts walked, ?_⟩
  · change _ = Fields.flag (decide _)
    rw [erasableEq, erasable]
  · change _ = bit (decide _)
    rw [recursiveEq, recursive]
  have minor := minor_of_row sup live levels declares sorts walked
  have opening := opening_of_row sup live premises.keyed described premises.formers
    premises.annotated declares sorts walked
  have equation := equation_of_row sup
    (Direct.operations_of_batch inv checks.helpers checks.grouped checks.reverse batch slot)
    checks.equations live levels described.recursor premises.staged declares
  exact {
    formed := ⟨_, declares.type ▸ formed_of_row sup live premises.formers⟩
    opening
    sorts := by
      change IndexedFieldSorts _ _ _ _ _ _ (decide _)
      rw [erasableEq]
      exact fieldSorts
    fold := by
      change MutualFields _ _ _ _ _ _ _ _ _ _ _ _ _ (decide _)
      rw [recursiveEq]
      exact fold
    separation
    minor
    equation }

/-- The frozen relation for every block layout with the shared parts of the
row's context. The field sorts and walked types do not depend on the layout. -/
theorem mutual_constructor (checks : Checks key) (hashes : LevelHash.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ e, valid e → Fields.LevelMeaning log e)
    (tests : SlotTests params events (Judgment.decoder key params events slot traces))
    (live : Active params events ctorRow r) :
    let d := Judgment.decoder key params events slot traces
    Premises key params pvs traces events d annotations ΓF ΓR b r →
    ∀ {ctor : Constructor}, Declares d traces r ctor →
    ∃ m sorts walked, b.members[(cell r.cur 148).val]? = some m ∧
      cell r.cur 110 = Fields.flag (layout d traces r sorts walked).erasable ∧
      cell r.cur 160 = bit (layout d traces r sorts walked).recursive ∧
      Placed d traces r ctor (layout d traces r sorts walked) ∧
      ∀ L : MutualLayout, Shares d traces r L →
        L.motives[(cell r.cur 148).val]? = some (readExpr d traces (cell r.cur 250)) ∧
        MutualConstructor annotations ΓF ΓR b L m (readExpr d traces (cell r.cur 250)) ctor
          (layout d traces r sorts walked) := by
  intro d premises ctor declares
  obtain ⟨m, sorts, walked, member, motive, erasable, recursive, placed, built⟩ :=
    built_of_batch checks hashes batch replay compress good prior sound tests live premises declares
  refine ⟨m, sorts, walked, member, erasable, recursive, placed, fun L shares => ⟨?_, ?_⟩⟩
  · rw [shares.motives]
    exact motive
  · refine Built.mutual ?_
    rw [shares.params, shares.prefixVars, shares.motives, shares.blockLevel]
    exact built

/-- A block of one member with one motive: the same row gives the relation of
the single recursive rule, and that of the indexed rule if its recursion bit
is zero. -/
theorem single_constructor (checks : Checks key) (hashes : LevelHash.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ e, valid e → Fields.LevelMeaning log e)
    (tests : SlotTests params events (Judgment.decoder key params events slot traces))
    (live : Active params events ctorRow r) {m : Member} (single : b.members = [m]) :
    let d := Judgment.decoder key params events slot traces
    Premises key params pvs traces events d annotations ΓF ΓR b r →
    (Arrays.readArray d traces (cell r.cur 259)).length = 1 →
    ∀ {ctor : Constructor}, Declares d traces r ctor →
    ∃ sorts walked,
      let cl := layout d traces r sorts walked
      let motive := readExpr d traces (cell r.cur 250)
      Arrays.readArray d traces (cell r.cur 259) = [motive] ∧
      cell r.cur 110 = Fields.flag cl.erasable ∧ cell r.cur 160 = bit cl.recursive ∧
      Placed d traces r ctor cl ∧
      RecursiveConstructor annotations ΓF ΓR b m ctor (Arrays.readArray d traces (cell r.cur 279))
        (Arrays.readArray d traces (cell r.cur 286)) motive cl.minor
        (d.readLevel (cell r.cur 199)) cl.erasable cl.recursive ∧
      (cell r.cur 160 = 0 →
        IndexedConstructor annotations ΓF ΓR b m ctor (Arrays.readArray d traces (cell r.cur 279))
          (Arrays.readArray d traces (cell r.cur 286)) motive cl.minor
          (d.readLevel (cell r.cur 199)) cl.erasable) := by
  intro d premises oneMotive ctor declares
  obtain ⟨m', sorts, walked, member, motiveAt, erasable, recursive, placed, built⟩ :=
    built_of_batch checks hashes batch replay compress good prior sound tests live premises declares
  rw [single] at member
  have first : (cell r.cur 148).val = 0 := by
    have := (List.getElem?_eq_some_iff.mp member).1
    simpa using this
  rw [first] at member motiveAt
  obtain rfl : m = m' := by simpa using member
  obtain ⟨x, motives⟩ := List.length_eq_one_iff.mp oneMotive
  have same : x = readExpr d traces (cell r.cur 250) := by
    change (Arrays.readArray d traces (cell r.cur 259))[0]? = _ at motiveAt
    simpa [motives] using motiveAt
  rw [same] at motives
  change Built _ _ _ _ _ _ (Arrays.readArray d traces (cell r.cur 259)) _ _ _ _ _ at built
  rw [motives] at built
  refine ⟨sorts, walked, motives, erasable, recursive, placed, built.recursive single,
    fun off => built.indexed single ?_⟩
  exact decide_eq_false (by rw [off]; decide)

end Batch

end VLean.K.Family.Constructor

#print axioms VLean.K.Family.Constructor.built_of_batch
#print axioms VLean.K.Family.Constructor.mutual_constructor
#print axioms VLean.K.Family.Constructor.single_constructor
