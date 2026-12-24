import Proof.K.AxiomSets.Union.Layout

/-! A member register and a prefix register refer to the same address
columns. The AIR sorts live rows by (set ID, prefix index), so the two
registers must agree whenever they refer to the same index. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Union

open Swirl LevelMax Expressions ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def idDiff : Swirl.Expr := minus (c 1) (.next 1)
private def indexStep : Swirl.Expr := minus (predExpr (.next 2)) (c 2)
private def idStep : Swirl.Expr := minus (predExpr (.next 1)) (c 1)
private def changed : Swirl.Expr := minus (c 3) (c 10)
private def transition : Swirl.Expr := .transition *ₑ (c 3 -ₑ .next 0)
private def sameId : Swirl.Expr := c 3 *ₑ c 8 -ₑ c 10

private def pairLayout (a : Air) : Bool :=
  a.zeros.contains transition && a.zeros.contains (Stores.off 3) &&
    (zeroTest (c 3) idDiff 8 9).all a.zeros.contains && a.zeros.contains sameId &&
    Range.splitMatches a (c 0) (c 1) (c 4) (c 5) &&
    Range.splitMatches a (c 0) (c 2) (c 6) (c 7) &&
    Range.splitMatches a (c 10) indexStep (c 11) (c 12) &&
    Range.splitMatches a changed idStep (c 13) (c 14)

def checkPrefixOrder (key : OracleCircuit) : Bool :=
  (key.circuit.airs[17]?).any pairLayout

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkPrefixOrder

def AxiomMember (events : List Event) (id : F) (address : J0.Digest) : Prop :=
  ((36, id :: address), (1 : F)) ∈ events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log}

private theorem locate {bus : Nat} {m : Member} {msg : List F}
    (batch : Batch key params pvs heights traces events) (internal : bus ≠ 2)
    (inv : checkBus key bus [m] = true) (air : m.air = 17)
    (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ a trace pv j, key.circuit.airs[17]? = some a ∧ traces[17]? = some (some trace) ∧
      pvs[a.id]? = some pv ∧ j < trace.size ∧
      let r := frameAt trace pv j
      Live events m params r ∧ msg = m.message.map (total params r) := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨count, hm, nonzero, notOne⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus internal sent
  obtain ⟨i, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, row, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨routing, complete⟩ := Bool.and_eq_true_iff.mp inv
  have actual : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have routed := List.all_eq_true.mp (List.all_eq_true.mp routing a (List.mem_of_getElem? airAt))
    it registered
  simp only [actual, bne_self_eq_false, Bool.false_or] at routed
  split at routed
  · have bit := Range.requestCountBit_sound routed (row_total row).1
    rw [show total params (frameAt trace pv j) it.count = count from congrArg Prod.snd eq] at bit
    exact (bit.elim nonzero notOne).elim
  obtain ⟨_, listed, provider⟩ := List.any_eq_true.mp routed
  cases List.mem_singleton.mp listed
  simp only [Bool.and_eq_true, beq_iff_eq] at provider
  obtain ⟨idAt, rfl⟩ := provider
  have index := (HeightLimit.covers_at cover airAt).1.symm.trans (idAt.trans air)
  subst i
  obtain ⟨out', row', included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (row'.symm.trans row)
  have checked := List.all_eq_true.mp complete m List.mem_cons_self
  simp only [air, airAt, Option.any_some, Member.matches, Bool.and_eq_true,
    List.contains_iff_mem] at checked
  obtain ⟨⟨⟨⟨⟨_, _⟩, guard⟩, zeros⟩, requests⟩, splits⟩ := checked
  have nz : cell (frameAt trace pv j).cur m.mult ≠ 0 := by
    intro off
    have value : -cell (frameAt trace pv j).cur m.mult = count := congrArg Prod.snd eq
    rw [off] at value
    exact nonzero value.symm
  have active := (row_total row).1 _ guard
  have live : cell (frameAt trace pv j).cur m.selector = 1 := by
    unfold Member.guard at active
    cases grouped : m.grouped <;>
      simp only [grouped, Bool.false_eq_true, ite_true, ite_false, total] at active <;>
      have zero := ((babyBear_mul_eq_zero _ _).mp active).resolve_right nz <;> grind
  refine ⟨a, trace, pv, j, airAt, traceAt, pvAt, hj, ⟨live, ?_, ?_, ?_⟩,
    (congrArg (fun e : Event => e.1.2) eq).symm⟩
  · intro poly listed
    exact (row_total row).1 _ (List.contains_iff_mem.mp (List.all_eq_true.mp zeros poly listed))
  · intro request listed
    exact included _ (L.row_emit row (List.contains_iff_mem.mp (List.all_eq_true.mp requests request listed)))
  · intro split listed on
    exact (Range.split_of_row batch.bounds row included (List.all_eq_true.mp splits split listed) on).2

private theorem pair_strict {a : Air} {trace : Trace} {pv : Array F}
    (batch : Batch key params pvs heights traces events)
    (inv : checkPrefixOrder key = true) (airAt : key.circuit.airs[17]? = some a)
    (traceAt : traces[17]? = some (some trace)) (pvAt : pvs[a.id]? = some pv) :
    ∀ i j, i < j → j < trace.size → cell (frameAt trace pv j).cur 0 = 1 →
      let l := (frameAt trace pv i).cur
      let r := (frameAt trace pv j).cur
      (cell l 1).val < (cell r 1).val ∨
        cell l 1 = cell r 1 ∧ (cell l 2).val < (cell r 2).val := by
  simp only [checkPrefixOrder, airAt, Option.any_some, pairLayout, Bool.and_eq_true,
    List.contains_iff_mem] at inv
  obtain ⟨⟨⟨⟨⟨⟨⟨trans, off⟩, test⟩, product⟩, idSplit⟩, indexSplit⟩, indexDiff⟩, keyDiff⟩ := inv
  have rows (j : Nat) (hj : j < trace.size) := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  have bounds (j : Nat) (hj : j < trace.size) (live : cell (frameAt trace pv j).cur 0 = 1) :
      (cell (frameAt trace pv j).cur 1).val < 2 ^ 28 ∧
      (cell (frameAt trace pv j).cur 2).val < 2 ^ 28 := by
    obtain ⟨_, row, included⟩ := rows j hj
    exact ⟨(Range.split_of_row batch.bounds row included idSplit live).2,
      (Range.split_of_row batch.bounds row included indexSplit live).2⟩
  have step (j : Nat) (hj : j + 1 < trace.size)
      (live : cell (frameAt trace pv (j + 1)).cur 0 = 1) :
      cell (frameAt trace pv j).cur 0 = 1 ∧
      (let l := (frameAt trace pv j).cur
       let r := (frameAt trace pv (j + 1)).cur
       (cell l 1).val < (cell r 1).val ∨
         cell l 1 = cell r 1 ∧ (cell l 2).val < (cell r 2).val) := by
    let r := frameAt trace pv j
    let s := frameAt trace pv (j + 1)
    obtain ⟨_, row, included⟩ := rows j (by omega)
    have next : r.next = s.cur := by simp [r, s, frameAt, Nat.mod_eq_of_lt hj]
    have notLast : r.last = false := by simp [r, frameAt, show j + 1 ≠ trace.size by omega]
    have gate := (row_total row).1 _ trans
    change total params r transition = 0 at gate
    simp only [transition, total, notLast, next] at gate
    have on : cell r.cur 3 = 1 := by grind
    have liveHere := Stores.live_of_off ((row_total row).1 _ off) (by rw [on]; decide)
    refine ⟨liveHere, ?_⟩
    have left := bounds j (by omega) liveHere
    have right := bounds (j + 1) hj live
    have indicator := zeroTest_sound (params := params) (r := r)
      (gate := c 3) (x := idDiff) (indicator := 8) (inverse := 9) on
      (fun p hp => (row_total row).1 _ (List.contains_iff_mem.mp (List.all_eq_true.mp test p hp)))
    have eq := (row_total row).1 _ product
    change total params r sameId = 0 at eq
    simp only [sameId, total, on, Fin.one_mul] at eq
    have diffEq : total params r idDiff = cell r.cur 1 - cell s.cur 1 := by
      simp only [idDiff, minus, total, next]; grind
    by_cases same : cell r.cur 1 = cell s.cur 1
    · have zero : total params r idDiff = 0 := by rw [diffEq, same]; grind
      rw [ite_eq_left zero] at indicator
      have active : cell r.cur 10 = 1 := by grind
      have gap := (Range.split_of_row batch.bounds row included indexDiff active).2
      have affine := Range.strictDifferenceMatches_sound (params := params) (r := r)
        (diff := indexStep) (left := c 2) (right := .next 2) (by decide)
      simp only [total, next] at affine
      exact .inr ⟨same, (Range.lt28 left.2 right.2 gap affine).1⟩
    · have ne : total params r idDiff ≠ 0 := by rw [diffEq]; grind
      rw [ite_eq_right ne] at indicator
      have active : total params r changed = 1 := by simp only [changed, minus, total, on]; grind
      have gap := (Range.split_of_row batch.bounds row included keyDiff active).2
      have affine := Range.strictDifferenceMatches_sound (params := params) (r := r)
        (diff := idStep) (left := c 1) (right := .next 1) (by decide)
      simp only [total, next] at affine
      exact .inl (Range.lt28 left.1 right.1 gap affine).1
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lt hj live
    obtain ⟨prior, adjacent⟩ := step j hj live
    by_cases same : i = j
    · simpa only [same] using adjacent
    · have earlier := ih (by omega) (by omega) prior
      rcases earlier with earlier | ⟨e, earlier⟩ <;> rcases adjacent with adjacent | ⟨f, adjacent⟩
      · exact .inl (Nat.lt_trans earlier adjacent)
      · exact .inl (f ▸ earlier)
      · exact .inl (e.symm ▸ adjacent)
      · exact .inr ⟨e.trans f, Nat.lt_trans earlier adjacent⟩

private def AtPrefix (key : OracleCircuit) (pvs : List (Array F)) (traces : List (Option Trace))
    (id index : F) (address chain : J0.Digest) : Prop :=
  ∃ a trace pv j, key.circuit.airs[17]? = some a ∧ traces[17]? = some (some trace) ∧
    pvs[a.id]? = some pv ∧ j < trace.size ∧
    let r := frameAt trace pv j
    cell r.cur 0 = 1 ∧ id = cell r.cur 1 ∧ index = cell r.cur 2 ∧
      address = rowDigest r 29 ∧ chain = rowDigest r 37

private theorem prefix_position {id n : F} {address chain : J0.Digest}
    (batch : Batch key params pvs heights traces events) (inventory : checkInventory key = true)
    (read : ReadsPrefix events id n address chain) (width : address.length = 8) :
    AtPrefix key pvs traces id n address chain := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inventory).1).2
  obtain ⟨a, trace, pv, j, ha, ht, hp, hj, row, eq⟩ :=
    locate batch (by decide : 35 ≠ 2) inv rfl read
  simp only [prefixRow, List.map_cons, List.map_append, words_eval, total] at eq
  change id :: n :: (address ++ chain) = cell (frameAt trace pv j).cur 1 ::
    cell (frameAt trace pv j).cur 2 :: (rowDigest (frameAt trace pv j) 29 ++ rowDigest (frameAt trace pv j) 37) at eq
  obtain ⟨hi, tail⟩ := List.cons.inj eq
  obtain ⟨hn, payload⟩ := List.cons.inj tail
  obtain ⟨hd, hc⟩ := List.append_inj payload (by simp [width, rowDigest])
  exact ⟨a, trace, pv, j, ha, ht, hp, hj, row.selected, hi, hn, hd, hc⟩

private theorem positions_agree {id n : F} {a b d e : J0.Digest}
    (batch : Batch key params pvs heights traces events) (order : checkPrefixOrder key = true)
    (left : AtPrefix key pvs traces id n a d) (right : AtPrefix key pvs traces id n b e) :
    a = b ∧ d = e := by
  obtain ⟨air, trace, pv, i, ha, ht, hp, hi, li, idi, ni, ai, di⟩ := left
  obtain ⟨air', trace', pv', j, ha', ht', hp', hj, lj, idj, nj, aj, dj⟩ := right
  cases Option.some.inj (ha.symm.trans ha')
  cases Option.some.inj (Option.some.inj (ht.symm.trans ht'))
  cases Option.some.inj (hp.symm.trans hp')
  have strict := pair_strict batch order ha ht hp
  have ids := idi.symm.trans idj
  have ns := ni.symm.trans nj
  have same : i = j := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · rcases strict i j lt hj lj with less | ⟨_, less⟩
      · rw [ids] at less
        exact (Nat.lt_irrefl _ less)
      · rw [ns] at less
        exact (Nat.lt_irrefl _ less)
    · rcases strict j i gt hi li with less | ⟨_, less⟩
      · rw [← ids] at less
        exact (Nat.lt_irrefl _ less)
      · rw [← ns] at less
        exact (Nat.lt_irrefl _ less)
  subst j
  exact ⟨ai.trans aj.symm, di.trans dj.symm⟩

theorem prefix_reads_agree {id n : F} {a b d e : J0.Digest}
    (batch : Batch key params pvs heights traces events) (inventory : checkInventory key = true)
    (order : checkPrefixOrder key = true)
    (left : ReadsPrefix events id n a d) (la : a.length = 8)
    (right : ReadsPrefix events id n b e) (lb : b.length = 8) :
    a = b ∧ d = e :=
  positions_agree batch order (prefix_position batch inventory left la)
    (prefix_position batch inventory right lb)

theorem pred_val {n : F} (pos : 0 < n.val) : (n - 1).val = n.val - 1 := by
  have eq : n - 1 = ofNat (n.val - 1) := by
    have add : ofNat (n.val - 1) + 1 = n := by
      apply Fin.ext
      rw [Fin.val_add]
      have small := n.isLt
      change ((n.val - 1) % 2013265921 + 1) % 2013265921 = n.val
      rw [Nat.mod_eq_of_lt (by omega : n.val - 1 < 2013265921),
        Nat.mod_eq_of_lt (by omega : n.val - 1 + 1 < 2013265921)]
      omega
    grind
  rw [eq]
  exact Nat.mod_eq_of_lt (by have := n.isLt; omega)

theorem absorb_snoc {start tail final block : J0.Digest} {blocks : List J0.Digest}
    (chain : J0.Absorb log start blocks tail) (step : (⟨tail, block, final⟩ : J0.Call) ∈ log) :
    J0.Absorb log start (blocks ++ [block]) final := by
  induction chain with
  | done => exact .step step .done
  | step h _ ih => exact .step h (ih step)

private theorem positioned_prefix_mem {id index len opened : F}
    {digest address target : J0.Digest}
    (batch : Batch key params pvs heights traces events) (inventory : checkInventory key = true)
    (order : checkStoreOrder key = true) (prefixOrder : checkPrefixOrder key = true)
    (compress : UnitCompressLogged log events) (read : Reads events id len opened digest)
    (targetAt : AtPrefix key pvs traces id index address target) (pos : 0 < index.val)
    {n : F} {last chain : J0.Digest} (bound : index.val ≤ n.val)
    (top : ReadsPrefix events id n last chain) (width : last.length = 8) :
    ∃ addresses : List J0.Digest, addresses.length = n.val ∧ address ∈ addresses ∧
      J0.Absorb log J0.zero ((80 :: len :: List.replicate 6 0) :: addresses) chain := by
  generalize hn : n.val = count
  induction count using Nat.strong_induction_on generalizing n last chain with
  | ind count ih =>
    by_cases same : index = n
    · have eq := (positions_agree batch prefixOrder (same ▸ targetAt)
        (prefix_position batch inventory top width)).1
      obtain ⟨prior, length, _, opening⟩ := prefix_opening batch inventory order compress read top width
      exact ⟨prior ++ [last], by simpa using length.trans hn, by simp [eq], opening⟩
    · have less : index.val < n.val :=
        Nat.lt_of_le_of_ne bound (fun h => same (Fin.ext h))
      obtain ⟨_, facts⟩ := prefix_of_read batch inventory order compress read top width
      obtain ⟨previous, step, first | more⟩ := facts.step
      · obtain ⟨rfl, _⟩ := first
        change index.val < 1 at less
        omega
      · obtain ⟨_, prior, previousRead, priorWidth, _⟩ := more
        have dec := pred_val facts.positive
        obtain ⟨addresses, length, mem, opening⟩ :=
          ih (n - 1).val (by omega) (by omega) previousRead priorWidth rfl
        refine ⟨addresses ++ [last], ?_, List.mem_append_left _ mem, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · simpa only [List.cons_append] using absorb_snoc opening step

/-- A member request forces an open store record. Its address occurs in the
logged opening, even if the caller initially knows only the digest. -/
theorem member_of_request {id : F} {address : J0.Digest}
    (batch : Batch key params pvs heights traces events) (inventory : checkInventory key = true)
    (order : checkStoreOrder key = true) (prefixOrder : checkPrefixOrder key = true)
    (requests : checkRequests key = true) (compress : UnitCompressLogged log events)
    (sent : AxiomMember events id address) :
    ∃ len digest addresses, Reads events id len 1 digest ∧
      Opens log addresses digest ∧ address ∈ addresses := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp requests).1).1
  obtain ⟨a, trace, pv, j, ha, ht, hp, hj, row, eq⟩ :=
    locate batch (by decide : 36 ≠ 2) inv rfl sent
  dsimp only [memberRow, List.map_cons, total, words_eval, List.cons.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  let r := frameAt trace pv j
  have live : cell r.cur 0 = 1 := row.selected
  have record := read_event row (by decide : setRead 1 17 18 19 ∈ memberRow.requests) live
  have on : cell r.cur 18 = 1 := by
    have z := row.gated (poly := c 18 -ₑ k 1) (by decide)
    simp only [total] at z
    grind
  rw [on] at record
  have nBound : (cell r.cur 2).val < 2 ^ 28 := row.bound List.mem_cons_self
  have predBound := row.bound (value := predExpr (c 2)) (lo := 15) (hi := 16)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have gapBound : (total params r (minus (c 17) (c 2))).val < 2 ^ 28 :=
    row.bound (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have pos := (Range.lt28 (left := 0) (right := cell r.cur 2) (by decide) nBound predBound
    (by simp only [predExpr, total]; grind)).1
  let gap := total params r (minus (c 17) (c 2))
  have gapEq : cell r.cur 2 + gap = cell r.cur 17 := by
    simp only [gap, minus, total]; grind
  change gap.val < 2 ^ 28 at gapBound
  have vals := congrArg Fin.val gapEq
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : (cell r.cur 2).val + gap.val < 2013265921)] at vals
  have le : (cell r.cur 2).val ≤ (cell r.cur 17).val := by omega
  have lenNe : cell r.cur 17 ≠ 0 := by
    intro h
    rw [h] at le
    exact (by omega : False)
  obtain ⟨last, top, width⟩ := (store_of_read batch inventory record).openNonempty rfl lenNe
  obtain ⟨addresses, length, mem, opening⟩ :=
    positioned_prefix_mem batch inventory order prefixOrder compress record
      ⟨a, trace, pv, j, ha, ht, hp, hj, live, rfl, rfl, rfl, rfl⟩ pos le top width
  have size : ofNat addresses.length = cell r.cur 17 := by
    rw [length]
    exact Fin.ext (Nat.mod_eq_of_lt (cell r.cur 17).isLt)
  exact ⟨_, _, addresses, record, by simpa only [Opens, size] using opening, mem⟩

theorem member_of_opening {id len flag : F} {digest address : J0.Digest} {addresses : List J0.Digest}
    (batch : Batch key params pvs heights traces events) (inventory : checkInventory key = true)
    (order : checkStoreOrder key = true) (prefixOrder : checkPrefixOrder key = true)
    (requests : checkRequests key = true) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (read : Reads events id len flag digest)
    (opening : Opens log addresses digest) (sent : AxiomMember events id address) :
    address ∈ addresses := by
  obtain ⟨_, _, _, other, got, mem⟩ :=
    member_of_request batch inventory order prefixOrder requests compress sent
  obtain ⟨_, _, rfl⟩ := reads_agree batch inventory order read other
  rwa [opening.unique good got]

end VLean.K.AxiomSets.Union
