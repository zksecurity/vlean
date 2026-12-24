import Proof.K.Family.Tele.Opening
import Proof.K.Family.Tele.Formation
import Proof.K.Judgment.Batch
import Proof.K.Expressions.Closure
import Spec.TermAdmission.Reserved

/-! Type formation and telescopes of staged blocks, docs/rules.md §9.3, on a
checked batch. A unit request on bus 65 gives the premises `formed` and
`independent` of the family rules, and a unit request on bus 76 gives their
relation `Opens`, with the shared parameters, the block-free parameter domains
and the sorts of the index domains.

The premises that remain are the meaning of the judgments below the rank of
the request, the slots that the membership tests compare, the agreement of the
annotation map with the committed addresses at the constants of the opened
domains, and the binder count that the caller of a telescope checks. -/

set_option autoImplicit false
namespace VLean.K.Family.Tele
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open CoreSoundness.Locality (Kept)
open Nested.Occur (SlotTests)

/-- The checks of the exported key that these interpretations rely on. -/
structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  expressions : Expressions.checkInventory key = true
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  gets : Arrays.checkGet key = true
  spines : Spine.checkInventory key = true
  inst : Instantiation.checkInventory key = true
  judgments : JudgmentRouting.checkInventory key = true
  ranks : Ranks.checkProviderInventory key = true
  spans : Spans.checkInventory key = true

/-- The inventory of the judgment rows has all but this development's lists. -/
theorem Checks.of_judgments {key : OracleCircuit} (inv : Judgment.Inventory key)
    (rows : checkInventory key = true) : Checks key :=
  ⟨rows, inv.expressions, inv.levels, inv.arrays, inv.get, inv.spines, inv.inst, inv.judgments,
    inv.ranks, inv.declarations.spans⟩

theorem Checks.parts {key : OracleCircuit} (checks : Checks key) :
    checkTelescope key = true ∧ checkFormation key = true ∧ checkOccurs key = true ∧
      checkAnnotation key = true ∧ Nested.Occur.checkIndMember key = true := by
  have rows := checks.rows
  simp only [checkInventory, Bool.and_eq_true, and_assoc] at rows
  exact rows

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {annotations : Nat → Option Nat}

/-- The stores and helper buses are interpreted from the batch itself. -/
theorem Support.of_batch (checks : Checks key)
    (batch : Batch key params pvs heights traces events) (agrees : d.Agrees traces events)
    (signed : SignedPins params) (tests : SlotTests params events d) :
    Support key params pvs heights traces events d := by
  obtain ⟨_, _, occurs, annotation, member⟩ := checks.parts
  have store : Judgment.Application.Store key params pvs heights traces events d :=
    ⟨batch, checks.expressions, checks.arrays, agrees⟩
  have arrays : Instantiation.ArrayReads events (Arrays.readArray d traces) :=
    ⟨fun req => (Arrays.expression_array batch checks.expressions checks.arrays agrees req).1,
      fun req => (Arrays.expression_array batch checks.expressions checks.arrays agrees req).2.2.1.lbr_eq⟩
  exact {
    store := store
    routing := Judgment.Routing.of_batch batch checks.judgments checks.ranks
    inst := fun req => Instantiation.inst_of_request batch checks.inst checks.expressions agrees arrays
      (fun req => Arrays.get batch checks.arrays checks.gets req (readExpr d traces)) req
    strips := fun known sent => strips_of_request store annotation
      (Spine.readsSpine store checks.spines) checks.gets signed known sent
    absent := fun sent => absent_of_request store occurs member tests sent
    gets := checks.gets }

/-! ### Shapes that the family rules use -/

/-- The names of the four annotations determine the annotation map. This
reduces `Pinned` to the correspondence between the name of one declaration and
its address. -/
theorem Pinned.of_names {names : Core.Admission.Reserved.History} {s : Nat} {address : List F}
    (optParam : address = ExportCore.paramDigest params 1552 ↔
      names s = some (.str .anonymous "optParam"))
    (autoParam : address = ExportCore.paramDigest params 1584 ↔
      names s = some (.str .anonymous "autoParam"))
    (outParam : address = ExportCore.paramDigest params 1616 ↔
      names s = some (.str .anonymous "outParam"))
    (semiOutParam : address = ExportCore.paramDigest params 1648 ↔
      names s = some (.str .anonymous "semiOutParam")) :
    Pinned params address (Core.Admission.Reserved.annotations names s) where
  optParam h := by simp [Core.Admission.Reserved.annotations, optParam.mp h]
  autoParam h := by simp [Core.Admission.Reserved.annotations, autoParam.mp h]
  outParam h := by simp [Core.Admission.Reserved.annotations, outParam.mp h]
  semiOutParam h := by simp [Core.Admission.Reserved.annotations, semiOutParam.mp h]
  other a b x y := by
    unfold Core.Admission.Reserved.annotations
    cases h : names s with
    | none => rfl
    | some n =>
      have na : n ≠ .str .anonymous "optParam" := fun e => a (optParam.mpr (e ▸ h))
      have nb : n ≠ .str .anonymous "autoParam" := fun e => b (autoParam.mpr (e ▸ h))
      have nx : n ≠ .str .anonymous "outParam" := fun e => x (outParam.mpr (e ▸ h))
      have ny : n ≠ .str .anonymous "semiOutParam" := fun e => y (semiOutParam.mpr (e ▸ h))
      simp [na, nb, nx, ny]

/-- A telescope split after the block's parameters. -/
structure Opened (annotations : Nat → Option Nat) (Γ : Context) (raw : Bool)
    (block shared : List Expr) (start count : Nat) (t : Expr)
    (params rest paramDomains domains : List Expr) (z : Expr) : Prop where
  opens : Opens annotations Γ raw shared.length t (params ++ rest) (paramDomains ++ domains) z
  paramCount : params.length = count
  paramDomainCount : paramDomains.length = count
  domainCount : domains.length = rest.length
  /-- Shared parameters are the block's, and their domains do not mention it. -/
  shared : shared.length = count → params = shared ∧ ∀ a ∈ paramDomains, Occurs a block false
  /-- Every domain after the parameters is a type if the telescope checks them. -/
  sorts : start = count + 1 → ∀ a ∈ domains, ∃ u, HasSort Γ a u

theorem Telescope.split {raw : Bool} {block shared xs ds : List Expr} {start count : Nat} {t z : Expr}
    (h : Telescope annotations Γ raw block shared start t xs ds z)
    (within : shared.length ≤ count) (all : count ≤ xs.length) :
    Opened annotations Γ raw block shared start count t (xs.take count) (xs.drop count)
      (ds.take count) (ds.drop count) z where
  opens := by
    rw [List.take_append_drop, List.take_append_drop]
    exact h.opens (within.trans all)
  paramCount := List.length_take_of_le all
  paramDomainCount := List.length_take_of_le (h.count ▸ all)
  domainCount := by simp [h.count]
  shared := by
    intro same
    constructor
    · refine List.ext_getElem? fun i => ?_
      by_cases small : i < count
      · have entry : xs[i]? = some (xs[i]'(small.trans_le all)) := List.getElem?_eq_getElem _
        rw [List.getElem?_take_of_lt small, entry]
        exact (h.parameters i _ (same ▸ small) entry).symm
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · intro a mem
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp mem
      have small : i < count := by
        have := (List.getElem?_eq_some_iff.mp at_i).1
        simp only [List.length_take] at this
        omega
      rw [List.getElem?_take_of_lt small] at at_i
      exact h.independent i a (same ▸ small) at_i
  sorts := by
    rintro rfl a mem
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_drop] at at_i
    exact h.sorts (count + i) a (by omega) (by omega) at_i

/-- The parameter domains avoid the block's constants whatever their universes. -/
theorem Opened.independent {raw : Bool} {block shared heads params rest paramDomains domains : List Expr}
    {start count : Nat} {t z : Expr}
    (h : Opened annotations Γ raw block shared start count t params rest paramDomains domains z)
    (same : shared.length = count) (blocks : SameSlots block heads) :
    ∀ a ∈ paramDomains, Occurs a heads false :=
  fun a mem => ((h.shared same).2 a mem).of_sameSlots blocks

/-! ### Requests of a checked batch -/

section Batch

variable {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}

/-- The support of a checked batch. The setup transcript supplies the negated
annotation addresses. -/
theorem Support.of_checked_batch {arena : Nat → Vector F 8} {log : Log} (keyChecks : KeyChecks key)
    (stores : Stores.checkInventory key = true) (checks : Checks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (replay : ExportCore.SetupReplay arena params log) (agrees : d.Agrees witness.traces events)
    (tests : SlotTests params events d) :
    Support key params witness.publicValues witness.heights witness.traces events d :=
  .of_batch checks (batch.expressionBatch keyChecks stores) agrees
    (Nested.View.annotationNegatives_of_replay replay) tests

/-- `open-tele-nil` and `open-tele-snoc`: a request on bus 76 opens `t`. The
caller checks that every parameter was opened (`all`). -/
theorem opens_of_checked_batch {arena : Nat → Vector F 8} {log : Log} (keyChecks : KeyChecks key)
    (stores : Stores.checkInventory key = true) (checks : Checks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (replay : ExportCore.SetupReplay arena params log) (agrees : d.Agrees witness.traces events)
    (tests : SlotTests params events d) {t block shared raw start xs ds z rank : F} {count : Nat}
    (sent : ((76, [t, block, shared, raw, start, xs, ds, z, rank]), (1 : F)) ∈ events)
    (below : Point.Below key params witness.publicValues witness.traces events
      (d.reading witness.traces) Γ rank.val)
    (known : ∀ A ∈ (Arrays.readArray d witness.traces ds).drop
      (Arrays.readArray d witness.traces shared).length,
      Kept (Known params witness.traces events d annotations) A)
    (within : (Arrays.readArray d witness.traces shared).length ≤ count)
    (all : count ≤ (Arrays.readArray d witness.traces xs).length) :
    Opened annotations Γ (rawBit raw) (Arrays.readArray d witness.traces block)
      (Arrays.readArray d witness.traces shared) start.val count (readExpr d witness.traces t)
      ((Arrays.readArray d witness.traces xs).take count)
      ((Arrays.readArray d witness.traces xs).drop count)
      ((Arrays.readArray d witness.traces ds).take count)
      ((Arrays.readArray d witness.traces ds).drop count) (readExpr d witness.traces z) :=
  (telescope_of_request (Support.of_checked_batch keyChecks stores checks batch replay agrees tests)
    checks.parts.1 sent below known).split within all

/-- `adm-family-type`: a request on bus 65 states that one type of the block is
formed in the context before the block and does not mention the block. -/
theorem formed_of_checked_batch {arena : Nat → Vector F 8} {log : Log} (keyChecks : KeyChecks key)
    (stores : Stores.checkInventory key = true) (checks : Checks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (replay : ExportCore.SetupReplay arena params log) (agrees : d.Agrees witness.traces events)
    (levels : d.readLevels = Arrays.readLevels witness.traces)
    (tests : SlotTests params events d) {block s last rank : F}
    (sent : ((65, [block, s, last, rank]), (1 : F)) ∈ events)
    (below : Point.Below key params witness.publicValues witness.traces events
      (d.reading witness.traces) Γ rank.val) :
    ∃ universes type, Formed params events d witness.traces Γ block s last rank universes type :=
  formed_of_request (Support.of_checked_batch keyChecks stores checks batch replay agrees tests)
    checks.parts.2.1 checks.spans levels sent below

end Batch

end VLean.K.Family.Tele

#print axioms VLean.K.Family.Tele.opens_of_checked_batch
#print axioms VLean.K.Family.Tele.formed_of_checked_batch
#print axioms VLean.K.Family.Tele.Formed.mutual
#print axioms VLean.K.Family.Tele.Formed.indexed
