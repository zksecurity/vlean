import Proof.K.AxiomSets.DigestOrder
import Proof.K.Instantiation.Rows
import Proof.K.Family.Constructors.Rows

/-! The constructor names of an admitted inductive, bus `CtorName` (53).

The only provider is AIR 205 (`direct-ctor-name`). Its rows are strictly
ordered by the slot of the inductive and then by the name of the constructor,
so an inductive and a name determine the constructor and its ordinal. The
comparison of two consecutive names is that of the axiom sets at other
columns. -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.K.Family.Constructors.Names
open Swirl AxiomSets ExportCore LevelMax

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The current name is at columns 4 to 11, the next name at the same
columns of the next row, and the witnesses start at column 20. -/
def compareColumn (i : Nat) : Swirl.Expr :=
  if 192 ≤ i then k 0
  else if i = 0 then c 17
  else if i = 47 then k 0
  else if 29 ≤ i && i < 37 then .next (4 + (i - 29))
  else if 48 ≤ i && i < 56 then c (4 + (i - 48))
  else if 64 ≤ i then c (20 + (i - 64))
  else if i = 2 || i = 17 then k 2
  else if i = 18 || i = 46 then k 1
  else k 0

/-- Translate the comparison of axiom sets into AIR 205. Its first gate
`cur 0 - cur 47` becomes column 17, which is set between two rows of one
inductive. -/
def rebase : Swirl.Expr → Swirl.Expr
  | .cur i => compareColumn i
  | .add a b =>
    if a = c 0 ∧ b = .mul (c 47) (k (-1)) then c 17
    else .add (rebase a) (rebase b)
  | .sub a b => .sub (rebase a) (rebase b)
  | .mul a b => .mul (rebase a) (rebase b)
  | .neg a => .neg (rebase a)
  | e => e

def comparePolynomials : List Swirl.Expr :=
  (((List.range 8).flatMap compareZeros) ++ [searching 8]).map rebase

def compareLookups : List Interaction :=
  ((List.range 8).flatMap compareRequests).map fun i =>
    { i with message := i.message.map rebase, count := rebase i.count }

/-- `CtorName(inductive 1, ordinal 3, constructor 2, name 4..11)`. -/
def provide : Interaction := ⟨53, c 1 :: c 3 :: c 2 :: (List.range' 4 8).map c, .neg (c 148), 0⟩

def next (i : Nat) : Swirl.Expr := .next i
def changed : Swirl.Expr := .add (c 12) (.mul (c 17) (k (-1)))
def difference : Swirl.Expr := .add (c 1) (.mul (next 1) (k (-1)))
def growth : Swirl.Expr := .add (.add (k (-1)) (next 1)) (.mul (c 1) (k (-1)))

/-- Column 12 marks a row with a live successor, and column 17 a live
successor of the same inductive. -/
def orderZeros : List Swirl.Expr :=
  [.mul (c 0) (.add (k (-1)) (c 0)), .mul .transition (.sub (c 12) (next 0)),
    .mul (.add (k 1) (.mul (c 0) (k (-1)))) (c 12), .mul (.add (k 1) (.mul (c 0) (k (-1)))) (c 148),
    .mul (c 12) (.mul difference (c 15)),
    .mul (c 12) (.sub (.mul difference (c 16)) (.add (k 1) (.mul (c 15) (k (-1))))),
    .sub (.mul (c 12) (c 15)) (c 17)]

def checkCompare (a : Air) : Bool :=
  comparePolynomials.all a.zeros.contains && compareLookups.all a.interactions.contains

def checkAir (a : Air) : Bool :=
  checkCompare a && orderZeros.all a.zeros.contains &&
    Range.splitMatches a (c 0) (c 1) (c 13) (c 14) && Range.splitMatches a changed growth (c 18) (c 19)

def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs[205]?).any checkAir &&
  key.circuit.airs.all fun a => a.interactions.all fun i =>
    i.bus != 53 || (if i.weight == 1 then Range.requestCountBit a.zeros i.count
      else a.id == 205 && i == provide)

private def compareFrame (params : Array F) (r : Frame) : Frame :=
  { r with cur := Array.ofFn (n := 192) fun i =>
      if i.val = 0 then 1 else total params r (compareColumn i.val) }

private theorem compareCell {params : Array F} {r : Frame}
    (on : cell r.cur 17 = 1) (i : Nat) :
    cell (compareFrame params r).cur i = total params r (compareColumn i) := by
  by_cases small : i < 192
  · simp [compareFrame, cell, small]
    intro eq
    subst i
    exact on.symm
  · have tooLarge : 192 ≤ i := by omega
    simp [compareFrame, cell, tooLarge, compareColumn, total]

private theorem rebase_total {params : Array F} {r : Frame} (on : cell r.cur 17 = 1)
    (e : Swirl.Expr) :
    total params r (rebase e) = total params (compareFrame params r) e := by
  induction e with
  | cur i => exact (compareCell (params := params) on i).symm
  | add a b ihA ihB =>
    simp only [rebase]
    split
    · next eq =>
      obtain ⟨rfl, rfl⟩ := eq
      simp [total, compareCell (params := params) on, compareColumn]
    · simp only [total, ihA, ihB]
  | sub a b ihA ihB => simp only [rebase, total, ihA, ihB]
  | mul a b ihA ihB => simp only [rebase, total, ihA, ihB]
  | neg a ih => simp only [rebase, total, ih]
  | lit | param | next | pv => simp only [rebase, total, compareFrame]
  | first => cases b : r.first <;> simp [rebase, total, compareFrame, b]
  | last | transition => cases b : r.last <;> simp [rebase, total, compareFrame, b]

private def fixedZeros := prefixRow.zeros.take 20
private def fixedRequests := prefixRow.requests.take 4

private theorem fixed_zero {params : Array F} {r : Frame} (on : cell r.cur 17 = 1)
    {poly : Swirl.Expr} (mem : poly ∈ fixedZeros) :
    total params (compareFrame params r) poly = 0 := by
  simp [fixedZeros, prefixRow, equalWords, zeroTest, words, predExpr, minus,
    List.range_succ] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [total, compareCell (params := params) on, compareColumn, on]
  decide

private theorem fixed_split {params : Array F} {r : Frame} (on : cell r.cur 17 = 1)
    {s : Split} (mem : s ∈ prefixRow.splits) :
    (total params (compareFrame params r) s.value).val < 2 ^ 28 := by
  simp [prefixRow] at mem
  rcases mem with rfl | rfl | rfl
  all_goals simp [total, predExpr, minus, compareCell (params := params) on, compareColumn]
  decide

private theorem rebase_emit {params : Array F} {r : Frame} (on : cell r.cur 17 = 1)
    (it : Interaction) :
    emit params r { it with message := it.message.map rebase, count := rebase it.count } =
      emit params (compareFrame params r) it := by
  simp only [emit, List.map_map, Function.comp_def, rebase_total on]

private theorem compare_digest {params : Array F} {r : Frame}
    (on : cell r.cur 17 = 1) :
    rowDigest (compareFrame params r) 48 = rowDigest r 4 ∧
    rowDigest (compareFrame params r) 29 = rowDigest { r with cur := r.next } 4 := by
  constructor <;> apply List.map_congr_left
  all_goals
    intro i hi
    have small := List.mem_range.mp hi
    rw [compareCell (params := params) on]
    simp [compareColumn, total, show ¬192 ≤ 48 + i by omega,
      show ¬192 ≤ 29 + i by omega,
      show 48 + i ≠ 47 by omega, show 29 + i ≠ 47 by omega, show ¬48 + i < 37 by omega,
      show 29 ≤ 29 + i by omega, show 29 + i < 37 by omega, show 48 ≤ 48 + i by omega,
      show 48 + i < 56 by omega]

private theorem digest_step {a : Air} {params : Array F} {r : Frame} {out events : List Event}
    (shape : checkCompare a = true) (bounds : Range.LookupBounds events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (on : cell r.cur 17 = 1) :
    rowDigest r 4 < rowDigest { r with cur := r.next } 4 := by
  simp only [checkCompare, Bool.and_eq_true] at shape
  let f := compareFrame params r
  let extra := fixedRequests.map (emit params f)
  have noRange {e : Event} (mem : e ∈ extra) : e.1.1 ≠ 0 ∧ e.1.1 ≠ 124 := by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp mem
    have buses : fixedRequests.all (fun i => i.bus != 0 && i.bus != 124) = true := by decide
    simpa [emit] using List.all_eq_true.mp buses it hit
  have extended : Range.LookupBounds (events ++ extra) :=
    ⟨fun x h => bounds.1 x ((List.mem_append.mp h).resolve_right (fun m => (noRange m).1 rfl)),
     fun x h => bounds.2 x ((List.mem_append.mp h).resolve_right (fun m => (noRange m).2 rfl))⟩
  have live : Live (events ++ extra) prefixRow params f := by
    refine ⟨?_, ?_, ?_, fun _ mem _ => fixed_split on mem⟩
    · change cell f.cur 0 = 1
      rw [compareCell (params := params) on]
      exact on
    · intro poly mem
      have decomposition : prefixRow.zeros =
          fixedZeros ++ ((List.range 8).flatMap compareZeros ++ [searching 8]) := by decide
      rw [decomposition, List.mem_append] at mem
      rcases mem with fixed | comp
      · exact fixed_zero on fixed
      · rw [← rebase_total on]
        apply L.row_zero accepted
        exact List.contains_iff_mem.mp (List.all_eq_true.mp shape.1 _
          (List.mem_map.mpr ⟨poly, comp, rfl⟩))
    · intro it mem
      have decomposition : prefixRow.requests =
          fixedRequests ++ (List.range 8).flatMap compareRequests := rfl
      rw [decomposition, List.mem_append] at mem
      rcases mem with fixed | comp
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨it, fixed, rfl⟩)
      · rw [← rebase_emit on it]
        apply List.mem_append_left
        apply included
        apply L.row_emit accepted
        exact List.contains_iff_mem.mp (List.all_eq_true.mp shape.2 _
          (List.mem_map.mpr ⟨it, comp, rfl⟩))
  have gate : total params f (minus (.cur 0) (.cur 47)) = 1 := by
    rw [← rebase_total on]
    exact on
  obtain ⟨left, right⟩ := compare_digest (params := params) on
  rw [← left, ← right]
  exact prefix_addresses_lt extended live gate

/-! ### Rows of the table -/

open Expressions (Batch)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- A live row that provides one constructor name. -/
private structure Row (key : OracleCircuit) (pvs : List (Array F)) (traces : List (Option Trace))
    (ind ordinal ctor : F) (name : List F) (a : Air) (trace : Trace) (pv : Array F) (j : Nat) : Prop where
  airAt : key.circuit.airs[205]? = some a
  traceAt : traces[205]? = some (some trace)
  pvAt : pvs[a.id]? = some pv
  inBounds : j < trace.size
  live : cell (frameAt trace pv j).cur 0 = 1
  ind : cell (frameAt trace pv j).cur 1 = ind
  ordinal : cell (frameAt trace pv j).cur 3 = ordinal
  ctor : cell (frameAt trace pv j).cur 2 = ctor
  name : rowDigest (frameAt trace pv j) 4 = name

private theorem locate (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {ind ordinal ctor : F} {name : List F}
    (sent : ((53, ind :: ordinal :: ctor :: name), (1 : F)) ∈ events) :
    ∃ a trace pv j, Row key pvs traces ind ordinal ctor name a trace pv j := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  obtain ⟨count, matched, notZero, notOne⟩ := Stores.match_local balance
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eventEq⟩ :=
    Stores.event_origin batch.evaluation matched
  have busEq : it.bus = 53 := congrArg (fun e : Event => e.1.1) eventEq
  simp only [checkInventory, Bool.and_eq_true] at checked
  have classified := List.all_eq_true.mp
    (List.all_eq_true.mp checked.2 a (List.mem_of_getElem? airAt)) it registered
  simp only [busEq, bne_self_eq_false, Bool.false_or] at classified
  split at classified
  · have bit := Range.requestCountBit_sound classified (row_total accepted).1
    rw [show total params (frameAt trace pv j) it.count = count from congrArg Prod.snd eventEq] at bit
    exact (bit.elim notZero notOne).elim
  · obtain ⟨idAt, same⟩ := Bool.and_eq_true_iff.mp classified
    obtain rfl := beq_iff_eq.mp same
    obtain rfl : index = 205 := (HeightLimit.covers_at cover airAt).1.symm.trans (beq_iff_eq.mp idAt)
    have shape := checked.1
    simp only [airAt, Option.any_some, checkAir, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem] at shape
    have zeros := fun e mem => (row_total accepted).1 e (shape.1.1.2 e mem)
    have boolean := zeros (.mul (c 0) (.add (k (-1)) (c 0))) (by simp [orderZeros])
    have off := zeros (.mul (.add (k 1) (.mul (c 0) (k (-1)))) (c 148)) (by simp [orderZeros])
    have mass : -cell (frameAt trace pv j).cur 148 = count := congrArg Prod.snd eventEq
    simp only [total] at boolean off
    have live : cell (frameAt trace pv j).cur 0 = 1 := by
      rcases (babyBear_mul_eq_zero _ _).mp boolean with zero | one
      · rw [zero] at off
        exact absurd (by grind) notZero
      · grind
    have payload := congrArg (fun e : Event => e.1.2) eventEq
    simp only [emit, provide, List.map_cons, total, List.cons.injEq] at payload
    exact ⟨a, trace, pv, j, airAt, traceAt, pvAt, hj, live, payload.1, payload.2.1, payload.2.2.1,
      payload.2.2.2⟩

/-- Rows are ordered by the inductive and then by the name. -/
private def Before (r s : Frame) : Prop :=
  (cell r.cur 1).val < (cell s.cur 1).val ∨
    cell r.cur 1 = cell s.cur 1 ∧ rowDigest r 4 < rowDigest s 4

private theorem Before.trans {r s t : Frame} (left : Before r s) (right : Before s t) : Before r t := by
  rcases left with lt | ⟨same, lt⟩ <;> rcases right with lt' | ⟨same', lt'⟩
  · exact .inl (lt.trans lt')
  · exact .inl (same' ▸ lt)
  · exact .inl (same ▸ lt')
  · exact .inr ⟨same.trans same', lt_trans lt lt'⟩

private theorem before_of_lt {a : Air} {trace : Trace} {pv : Array F}
    (batch : Batch key params pvs heights traces events) (shape : checkAir a = true)
    (airAt : key.circuit.airs[205]? = some a) (traceAt : traces[205]? = some (some trace))
    (pvAt : pvs[a.id]? = some pv) {i j : Nat} (lt : i < j) (inside : j < trace.size)
    (live : cell (frameAt trace pv j).cur 0 = 1) :
    Before (frameAt trace pv i) (frameAt trace pv j) := by
  simp only [checkAir, Bool.and_eq_true] at shape
  obtain ⟨⟨⟨compare, zeros⟩, own⟩, grows⟩ := shape
  have indBound (n : Nat) (hn : n < trace.size) (on : cell (frameAt trace pv n).cur 0 = 1) :
      (cell (frameAt trace pv n).cur 1).val < 2 ^ 28 := by
    obtain ⟨out, accepted, included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hn
    exact (Range.split_of_row batch.bounds accepted included own on).2
  have step (n : Nat) (hn : n + 1 < trace.size)
      (nextLive : cell (frameAt trace pv (n + 1)).cur 0 = 1) :
      cell (frameAt trace pv n).cur 0 = 1 ∧ Before (frameAt trace pv n) (frameAt trace pv (n + 1)) := by
    obtain ⟨out, accepted, included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt (j := n) (by omega)
    simp only [List.all_eq_true, List.contains_iff_mem] at zeros
    have zero := fun e mem => (row_total accepted).1 e (zeros e mem)
    have nextCur : (frameAt trace pv n).next = (frameAt trace pv (n + 1)).cur := by
      simp [frameAt, Nat.mod_eq_of_lt hn]
    have notLast : (frameAt trace pv n).last = false := by
      simp [frameAt, show n + 1 ≠ trace.size by omega]
    have gate := zero (.mul .transition (.sub (c 12) (next 0))) (by simp [orderZeros])
    have off := zero (.mul (.add (k 1) (.mul (c 0) (k (-1)))) (c 12)) (by simp [orderZeros])
    have same := zero (.mul (c 12) (.mul difference (c 15))) (by simp [orderZeros])
    have inverse := zero (.mul (c 12) (.sub (.mul difference (c 16))
      (.add (k 1) (.mul (c 15) (k (-1)))))) (by simp [orderZeros])
    have inner := zero (.sub (.mul (c 12) (c 15)) (c 17)) (by simp [orderZeros])
    simp only [total, difference, next, notLast, nextCur, nextLive] at gate off same inverse inner
    have on : cell (frameAt trace pv n).cur 12 = 1 := by grind
    rw [on] at off same inverse inner
    have here : cell (frameAt trace pv n).cur 0 = 1 := by grind
    refine ⟨here, ?_⟩
    by_cases ind : cell (frameAt trace pv n).cur 1 = cell (frameAt trace pv (n + 1)).cur 1
    · have both : cell (frameAt trace pv n).cur 17 = 1 := by rw [ind] at inverse; grind
      refine .inr ⟨ind, ?_⟩
      simpa only [rowDigest, nextCur] using digest_step compare batch.bounds accepted included both
    · have apart : cell (frameAt trace pv n).cur 15 = 0 := by
        have product : (cell (frameAt trace pv n).cur 1 + cell (frameAt trace pv (n + 1)).cur 1 * -1) *
            cell (frameAt trace pv n).cur 15 = 0 := by grind
        exact ((babyBear_mul_eq_zero _ _).mp product).resolve_left (fun zero => ind (by grind))
      have gap := (Range.split_of_row batch.bounds accepted included grows (by
        simp only [changed, total, on]
        grind)).2
      exact .inl (Instantiation.lt_of_split (indBound n (by omega) here) gap (by
        simp only [growth, next, total, nextCur]
        grind))
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨prior, strict⟩ := step j inside live
    by_cases same : i = j
    · simpa only [same] using strict
    · exact (ih (by omega) (by omega) prior).trans strict

/-- An inductive and a constructor name determine the ordinal and the slot
of the constructor. -/
theorem same_name (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {ind ordinal ctor ordinal' ctor' : F} {name : List F}
    (left : ((53, ind :: ordinal :: ctor :: name), (1 : F)) ∈ events)
    (right : ((53, ind :: ordinal' :: ctor' :: name), (1 : F)) ∈ events) :
    ordinal = ordinal' ∧ ctor = ctor' := by
  obtain ⟨a, trace, pv, i, one⟩ := locate batch checked left
  obtain ⟨b, trace', pv', j, two⟩ := locate batch checked right
  cases Option.some.inj (one.airAt.symm.trans two.airAt)
  cases Option.some.inj (Option.some.inj (one.traceAt.symm.trans two.traceAt))
  cases Option.some.inj (one.pvAt.symm.trans two.pvAt)
  have shape := (Bool.and_eq_true_iff.mp checked).1
  simp only [one.airAt, Option.any_some] at shape
  have absurdOrder {r s : Frame} (h : Before r s) (inds : cell r.cur 1 = cell s.cur 1)
      (names : rowDigest r 4 = rowDigest s 4) : False := by
    rcases h with lt | ⟨_, lt⟩
    · rw [inds] at lt; exact lt_irrefl _ lt
    · rw [names] at lt; exact lt_irrefl _ lt
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact (absurdOrder (before_of_lt batch shape one.airAt one.traceAt one.pvAt lt two.inBounds two.live)
      (one.ind.trans two.ind.symm) (one.name.trans two.name.symm)).elim
  · exact ⟨one.ordinal.symm.trans two.ordinal, one.ctor.symm.trans two.ctor⟩
  · exact (absurdOrder (before_of_lt batch shape one.airAt one.traceAt one.pvAt gt one.inBounds one.live)
      (two.ind.trans one.ind.symm) (two.name.trans one.name.symm)).elim

end VLean.K.Family.Constructors.Names
