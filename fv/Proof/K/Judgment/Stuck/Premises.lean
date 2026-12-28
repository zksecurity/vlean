import Proof.K.Judgment.Stuck.Concat
import Proof.K.Judgment.Requests

/-! Unit declaration reads and the checked rank descent used by Stuck. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Stuck
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (Member natural)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- Slot tags tested by these rows. The inductive tag is interpreted by
the separate `isInd` field of the declarations. -/
def slotTag (code : F) : Option SlotKind :=
  match code.val with
  | 6 => some .recursorSlot
  | 9 => some .quotLiftSlot
  | 10 => some .quotIndSlot
  | _ => none

structure ReadsDeclarations (Γ : Context) (d : Decoders) (events : List Event) : Prop where
  kind : ∀ {i code tail kind}, ((7, i :: code :: tail), (1 : F)) ∈ events →
    slotTag code = some kind → Γ.1.kind (d.slot i) = kind
  /-- An admission row reads its own slot before publication. Only
  request these point kinds at a Stuck row that uses the head. -/
  pointHead : ∀ {params r code tail}, Active params events const r →
    ((7, cell r.cur 21 :: code :: tail), (1 : F)) ∈ events →
    (code = 0 → Γ.1.kind (d.slot (cell r.cur 21)) = .axiomSlot) ∧
    (code = 3 → Γ.1.kind (d.slot (cell r.cur 21)) = .opaqueSlot)
  theoremHead : ∀ {params r tail}, Active params events recOpaque r → cell r.cur 165 = 1 →
    ((7, cell r.cur 173 :: 2 :: tail), (1 : F)) ∈ events →
    Γ.1.kind (d.slot (cell r.cur 173)) = .theoremSlot
  /-- A slot of a future family can already be in the store. A published
  inductive or constructor fact identifies the family used by these rows. -/
  inductiveSlot : ∀ {i tail}, ((7, i :: 4 :: tail), (1 : F)) ∈ events →
    ((∃ np ni nc flag, Γ.2.indData (d.slot i) np ni nc flag) ∨
      ∃ ctor ordinal, Γ.2.ctorOf ctor (d.slot i) ordinal) →
    Γ.2.isInd (d.slot i) = true
  publicSlot : Normal.ReadsPublic Γ.1 d events
  recData : Normal.ReadsRecData Γ.1 d events
  indData : ∀ {i np ni nc flag rank : F}, ((84, [i, np, ni, nc, flag, rank]), (1 : F)) ∈ events →
    Γ.2.indData (d.slot i) np.val ni.val nc.val flag.val
  ctorOf : ∀ {i ind : F}, ((86, [i, ind, 0]), (1 : F)) ∈ events → Γ.2.ctorOf (d.slot i) (d.slot ind) 0
  ctorData : ∀ {i np nf rank : F}, ((85, [i, np, nf, rank]), (1 : F)) ∈ events →
    Γ.2.ctorData (d.slot i) np.val nf.val rank.val
  recK : ∀ {i np rank : F}, ((83, [i, np, rank]), (1 : F)) ∈ events → Γ.2.recK (d.slot i) np.val rank.val
  succ : ∀ {i : F}, ((147, [i, 15, 0]), (1 : F)) ∈ events →
    Γ.1.natOpClass (d.slot i) = 15 ∧ Γ.1.eliminator (d.slot i) = false

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {m : LevelNorm.Member}

theorem gated_request (h : Active params events m r) {gate : Swirl.Expr} {bus : Nat}
    {msg : List Swirl.Expr} (mem : gated m.selector gate bus msg ∈ m.reads)
    (enabled : total params r gate = 1) : ((bus, msg.map (total params r)), (1 : F)) ∈ events := by
  simpa only [gated, emit, total, h.live, enabled, Fin.one_mul] using h.send mem

theorem gated_zero (h : Active params events m r) {gate e : Swirl.Expr}
    (mem : (c m.selector *ₑ gate) *ₑ e ∈ m.zeros)
    (enabled : total params r gate = 1) : total params r e = 0 := by
  simpa only [total, h.live, enabled, Fin.one_mul] using h.zero mem

theorem gated_column (h : Active params events m r) {gate rhs : Swirl.Expr} {col : Nat}
    (mem : (c m.selector *ₑ gate) *ₑ (c col -ₑ rhs) ∈ m.zeros)
    (enabled : total params r gate = 1) : cell r.cur col = total params r rhs := by
  have zero := gated_zero h mem enabled
  simp only [total] at zero
  grind

theorem bit (h : Active params events m r) {col : Nat} (mem : boolPoly m.selector col ∈ m.zeros) :
    ∃ b : Bool, cell r.cur col = if b then 1 else 0 := by
  have zero := h.poly (e := .mul (c col) (.add (k (-1)) (c col))) mem
  simp only [total] at zero
  rcases (babyBear_mul_eq_zero _ _).mp zero with off | on
  · exact ⟨false, off⟩
  · exact ⟨true, by grind⟩

theorem closed (h : Active params events m r) (store : Store key params pvs heights traces events d)
    {subject : Nat} (sent : Normal.record m.selector 3 subject 9 ∈ m.reads)
    (zero : LevelNorm.on m.selector (c (subject+5)) ∈ m.zeros) :
    (readExpr d traces (cell r.cur subject)).lbr = 0 := by
  have z : cell r.cur (subject+5) = 0 := h.poly zero
  rw [store.lbr (h.expr sent), z]
  rfl

theorem smaller (h : Active params events m r) {gate : Swirl.Expr} {parent rank : Nat}
    (own : natural m.selector parent ∈ m.splits) (split : child gate parent rank ∈ m.splits)
    (on : total params r gate = 1) (bound : (cell r.cur rank).val < 2 ^ 28) :
    (cell r.cur rank).val < (cell r.cur parent).val :=
  (Range.lt28 bound (h.natBound own) (h.bound split on)
    (Range.strictDifferenceMatches_sound (left := c rank) (right := c parent)
      (by simp [Range.strictDifferenceMatches, child, Normal.childDifference, Normal.previous]))).1

theorem stuckBelow (h : Active params events m r) (batch : Batch key params pvs heights traces events)
    (ranges : Normal.checkStuckRanks key = true)
    {gate : Swirl.Expr} {parent id rank : Nat} {neutral : Bool}
    (own : natural m.selector parent ∈ m.splits) (split : child gate parent rank ∈ m.splits)
    (on : total params r gate = 1)
    (sent : ((148, [cell r.cur id, if neutral then 1 else 0, cell r.cur rank]), (1 : F)) ∈ events)
    (earlier : Normal.StuckBelow (d.reading traces) Γ events (cell r.cur parent).val) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur id)) neutral :=
  earlier (smaller h own split on (Normal.stuckRankBound batch ranges sent)) sent

theorem inferBelow (h : Active params events m r) (routing : Routing key params pvs traces events)
    {gate : Swirl.Expr} {parent id ty rank : Nat}
    (own : natural m.selector parent ∈ m.splits) (split : child gate parent rank ∈ m.splits)
    (on : total params r gate = 1)
    (sent : ((19, [cell r.cur id, cell r.cur ty, cell r.cur rank]), (1 : F)) ∈ events)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val) :
    Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur id)) (readExpr d traces (cell r.cur ty)) := by
  obtain ⟨bound, supplies⟩ := routing.ranked (bus := 19) (pre := [cell r.cur id, cell r.cur ty]) (by decide) sent
  exact earlier.infer (smaller h own split on bound) supplies

theorem optionalRed (h : Active params events m r) (routing : Routing key params pvs traces events)
    {site : OptionalRed} {parent : Nat}
    (test : ∀ e ∈ site.zeros m.selector, e ∈ m.zeros)
    (read : site.request m.selector ∈ m.reads)
    (own : natural m.selector parent ∈ m.splits) (split : site.split m.selector parent ∈ m.splits)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur parent).val) :
    Reduces Γ (readExpr d traces (cell r.cur site.input)) (readExpr d traces (cell r.cur site.output)) := by
  by_cases same : cell r.cur site.input = cell r.cur site.output
  · exact .inl (congrArg (readExpr d traces) same)
  · have nz : total params r site.difference ≠ 0 := by
      intro z
      apply same
      unfold OptionalRed.difference at z
      split at z <;> simp only [total] at z <;> grind
    have indicator := h.test (value := site.difference) (bit := site.bit) (inverse := site.bit+1)
      (fun e mem => test e (List.mem_append_left _ mem))
    rw [ite_eq_right nz] at indicator
    have gatePoly := h.poly (e := complement site.bit -ₑ site.gate)
      (test _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have active : total params r site.gate = 1 := by
      simp only [complement, total, indicator, Fin.zero_mul, Fin.add_zero] at gatePoly
      grind
    have sent : ((20, [cell r.cur site.input, cell r.cur site.output, cell r.cur site.rank]), (1 : F)) ∈ events :=
      gated_request h read active
    obtain ⟨bound, supplies⟩ := routing.ranked
      (bus := 20) (pre := [cell r.cur site.input, cell r.cur site.output]) (by decide) sent
    have on : total params r (c m.selector *ₑ site.gate) = 1 := by
      simp only [total, h.live, active, Fin.one_mul]
    exact .inr (earlier.red (smaller h own split on bound) supplies)

theorem readLevelNil (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces) {i p e n l : F}
    (sent : ((6, [i, 0, p, e, n, l]), (1 : F)) ∈ events) : d.readLevels i = [] := by
  have view := Arrays.view (b := .level) store.batch store.arrays sent
  rcases view.cases with ⟨_, nil⟩ | ⟨bad, _⟩
  · simp [reader, Arrays.readLevels, nil]
  · exact ((by decide : (0 : F) ≠ 1) bad).elim

theorem readLevelZero (store : Store key params pvs heights traces events d)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    {i : F} {tail : List F} (sent : ((4, i :: 0 :: tail), (1 : F)) ∈ events) :
    d.readLevel i = .zero := by
  obtain ⟨s, trace, j, bus, found⟩ := store.batch.lookup (.inr rfl) sent
  have isLevel : s = .level := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  have tag : cell (frameAt trace #[] j).cur 7 = 0 := (List.cons.inj found.fieldsEq).1.symm
  rw [reader]
  have den := (Arrays.levels store.batch level) trace j i _ found
  cases den.constructor with
  | zero _ eq => exact eq
  | param kind _ | succ kind _ _ _ | max kind _ _ _ _ _ | imax kind _ _ _ _ _ =>
    rw [tag] at kind
    contradiction

theorem guard {w : VLean.Expr} {neutral : Bool}
    (row : RecursorRows.Guard Γ.1 Γ.2 (Recursive.buses (Recursive.Full Γ.1 Γ.2)) w neutral) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) w neutral :=
  .step _ (.guard row) (fun _ premise => premise)

end VLean.K.Judgment.Stuck
