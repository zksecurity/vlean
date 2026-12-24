import Proof.K.ClosedExpr.Routing
import Proof.K.Expressions.Constructor
import Proof.K.Expressions.Digest

/-! LiteralCommit (92) authenticates which unary Expr row carries the
commitment. Opening the literal payload remains a separate obligation. -/

set_option autoImplicit false
namespace VLean.K.ClosedExpr
open Swirl J0 Expressions
open private indexExpr_total from Proof.K.Stores.Rows
local notation "c" => Swirl.Expr.cur

private def unaryStore : Stores.Store := .expr 1

private def commitProvider : Interaction :=
  ⟨92, unaryStore.indexExpr :: (List.range' 102 8).map c, .neg (c 110), 0⟩

private def commitOff : Swirl.Expr :=
  .mul (.add (.add (.lit 1) (.mul (c 54) (.lit (-1)))) (.mul (c 79) (.lit (-1)))) (c 110)

private def selectors : List Swirl.Expr :=
  [.sub (.mul (c 0) (c 52)) (c 54), .sub (.mul (c 0) (c 77)) (c 79)]

def checkCommitInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    a.interactions.all fun i => i.bus != 92 ||
      (if i.weight == 1 then Range.requestCountBit a.zeros i.count
       else a.id == unaryStore.air && i == commitProvider)) &&
  (key.circuit.airs[unaryStore.air]?).any (fun a =>
    (commitOff :: selectors).all a.zeros.contains &&
    (Compression.countBit a.zeros (c 0) && a.interactions.contains commitProvider))

private theorem commit_inventory_at {key : OracleCircuit} {a : Air} {i : Interaction}
    (checked : checkCommitInventory key = true)
    (airMem : a ∈ key.circuit.airs) (registered : i ∈ a.interactions) (bus : i.bus = 92) :
    Range.requestCountBit a.zeros i.count = true ∨
      a.id = unaryStore.air ∧ i = commitProvider := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem)
    i registered
  simp only [bus, bne_self_eq_false, Bool.false_or] at h
  split at h
  · exact .inl h
  · exact .inr (by simpa only [Bool.and_eq_true, beq_iff_eq] using h)

private theorem store_of_commit {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id : F} {digest : Digest} (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkCommitInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (sent : ((92, id :: digest), (1 : F)) ∈ events) :
    ∃ trace j fields, Stores.ReadAt traces (.expr 1) trace j id fields ∧
      let row := (frameAt trace #[] j).cur
      digest = L.cols row 102 8 ∧ (cell row 9 = 9 ∨ cell row 9 = 10) := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, notZero, notOne⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide : 92 ≠ 2) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, _, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  rcases commit_inventory_at checked (List.mem_of_getElem? airAt) registered
    (congrArg (fun e : Event => e.1.1) eq) with bit | ⟨idAt, rfl⟩
  · have count := Range.requestCountBit_sound bit (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = m from congrArg Prod.snd eq] at count
    exact (count.elim notZero notOne).elim
  · have indexEq := (HeightLimit.covers_at cover airAt).1.symm.trans idAt
    subst index
    let r := frameAt trace pv j
    have shape := (Bool.and_eq_true_iff.mp checked).2
    simp only [airAt, Option.any_some, Bool.and_eq_true] at shape
    have zeros := (row_total accepted).1
    have z (poly : Swirl.Expr) (mem : poly ∈ commitOff :: selectors) := zeros poly
      (List.contains_iff_mem.mp (List.all_eq_true.mp shape.1 poly mem))
    have off := z commitOff (by simp)
    have count : -cell r.cur 110 = m := congrArg Prod.snd eq
    have nonzero : cell r.cur 110 ≠ 0 := by
      intro h
      rw [h] at count
      exact notZero count.symm
    have on := ((babyBear_mul_eq_zero _ _).mp off).resolve_right nonzero
    simp only [total] at on
    have live : cell r.cur 0 = 1 := by
      rcases Compression.countBit_sound shape.2.1 zeros with inactive | active
      · have natGate := z (.sub (.mul (c 0) (c 52)) (c 54)) (by simp [selectors])
        have strGate := z (.sub (.mul (c 0) (c 77)) (c 79)) (by simp [selectors])
        change cell r.cur 0 = 0 at inactive
        simp only [total] at natGate strGate
        grind
      · exact active
    have message := congrArg (fun e : Event => e.1.2) eq
    simp only [emit, commitProvider, List.map_cons, indexExpr_total, List.map_map,
      Function.comp_def, total] at message
    obtain ⟨indexEq, digestEq⟩ := List.cons.inj message
    let fields := unaryStore.fields r.cur
    have found : Stores.ReadAt traces (.expr 1) trace j id fields :=
      ⟨traceAt, hj, live, indexEq.symm, rfl⟩
    have checkedRow := batch.checkedRow exprChecked found
    refine ⟨trace, j, fields, found, digestEq.symm, ?_⟩
    rcases checkedRow.kind1 with sort | nat | string
    · have natOff := checkedRow.gate9.2 (by rw [sort]; decide)
      have strOff := checkedRow.gate10.2 (by rw [sort]; decide)
      change cell r.cur 54 = 0 at natOff
      change cell r.cur 79 = 0 at strOff
      rw [natOff, strOff] at on
      exact False.elim ((by decide : ¬ (1 : F) + 0 * (-1) + 0 * (-1) = 0) on)
    · exact .inl nat
    · exact .inr string

theorem ProviderRow.literal_store {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
    {id : F} {digest : Digest}
    (provider : ProviderRow key params pvs traces events .literal a trace pv j out id digest)
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (commitChecked : checkCommitInventory key = true)
    (exprChecked : Expressions.checkInventory key = true) :
    ∃ storeTrace pos,
      Stores.ReadAt traces (.expr 1) storeTrace pos id (L.cols (frameAt trace pv j).cur 2 8) ∧
      let row := (frameAt storeTrace #[] pos).cur
      digest = L.cols row 102 8 ∧ (cell row 9 = 9 ∨ cell row 9 = 10) := by
  have sent := provider.input checked (show (⟨92, 1, 217⟩ : Input) ∈ Kind.literal.inputs from
    List.mem_cons_self)
  change ((92, cell (frameAt trace pv j).cur 1 :: L.cols (frameAt trace pv j).cur 217 8), (1 : F)) ∈ events at sent
  have digestEq : digest = L.cols (frameAt trace pv j).cur 217 8 := provider.digestEq
  rw [← provider.idEq, ← digestEq] at sent
  obtain ⟨storeTrace, pos, _, commitRow, digestEq, kind⟩ :=
    store_of_commit batch commitChecked exprChecked sent
  obtain ⟨arity, exprTrace, exprPos, exprRow⟩ := batch.lookupExpr (provider.expr checked)
  obtain ⟨_, sameTrace, samePos, fields⟩ := exprRow.unique batch.stores batch.evaluation batch.bounds
    (show (Stores.Store.expr arity).bus = (Stores.Store.expr 1).bus from rfl) commitRow
  subst storeTrace
  subst pos
  rw [← fields] at commitRow
  exact ⟨exprTrace, exprPos, commitRow, digestEq, kind⟩

/-- At the actual literal provider and its matched Expr/commit store row,
the log has an opening tagged for that literal, and the shared reference
agrees with the decoder at the store's count and commitment. -/
def LiteralAuthentication (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (log : Log)
    (decoders : Decoders) (refs : References) : Prop :=
  ∀ {a trace pv j out id digest storeTrace pos},
    ProviderRow key params pvs traces events .literal a trace pv j out id digest →
    Stores.ReadAt traces (.expr 1) storeTrace pos id (L.cols (frameAt trace pv j).cur 2 8) →
    let row := (frameAt storeTrace #[] pos).cur
    let count := cell row 10
    let commit : EndToEnd.Digest := Vector.ofFn fun i => cell row (102 + i.val)
    digest = L.cols row 102 8 →
    (cell row 9 = 9 → (∃ tail rest, Absorb log zero ((24 :: tail) :: rest) digest) ∧
      refs.nat digest = Core.Arithmetic.decode (decoders.readNat id count commit).val.digits) ∧
    (cell row 9 = 10 → (∃ tail rest, Absorb log zero ((25 :: tail) :: rest) digest) ∧
      refs.string digest = (decoders.readString id count commit).val)

end VLean.K.ClosedExpr
