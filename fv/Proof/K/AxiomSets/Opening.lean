import Proof.K.AxiomSets.StoreOrder
import Proof.K.AxiomSets.DigestOrder

set_option autoImplicit false
namespace VLean.K.AxiomSets

open Swirl LevelMax ExportCore Expressions

local notation "c" => Swirl.Expr.cur

private def countHeader (len : F) : J0.Digest := 80 :: len :: List.replicate 6 0

structure PrefixFacts (events : List Event) (log : J0.Log) (id index len : F)
    (last digest : J0.Digest) : Prop where
  positive : 0 < index.val
  leLength : index.val ≤ len.val
  step : ∃ previous,
    (⟨previous, last, digest⟩ : J0.Call) ∈ log ∧
    ((index = 1 ∧ (⟨J0.zero, countHeader len, previous⟩ : J0.Call) ∈ log) ∨
      (index ≠ 1 ∧ ∃ priorAddress,
        ReadsPrefix events id (index - 1) priorAddress previous ∧
          priorAddress.length = 8 ∧ priorAddress < last))

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {id index len opened : F} {digest last : J0.Digest}

theorem prefix_of_read (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (compress : UnitCompressLogged log events)
    (set : Reads events id len opened digest)
    {chain : J0.Digest} (sent : ReadsPrefix events id index last chain) (width : last.length = 8) :
    opened = 1 ∧ PrefixFacts events log id index len last chain := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inventory).1).2
  obtain ⟨r, row, eq⟩ := receive_single batch (by decide : 35 ≠ 2) inv sent
  simp only [prefixRow, List.map_append, List.map_cons, total, words_eval] at eq
  change id :: index :: (last ++ chain) =
    cell r.cur 1 :: cell r.cur 2 :: (rowDigest r 29 ++ rowDigest r 37) at eq
  have idEq := (List.cons.inj eq).1
  have indexEq := (List.cons.inj (List.cons.inj eq).2).1
  have payload := (List.cons.inj (List.cons.inj eq).2).2
  obtain ⟨lastEq, chainEq⟩ := List.append_inj payload (by simp [width, rowDigest])
  subst id index last chain
  have live : cell r.cur 0 = 1 := row.selected
  have record := read_event row (by decide : setRead 1 17 18 19 ∈ prefixRow.requests) live
  obtain ⟨rfl, flag, _⟩ := reads_agree batch inventory order set record
  have on : cell r.cur 18 = 1 := by
    have z := row.gated (poly := .sub (c 18) (.lit 1)) (by decide)
    simp only [total] at z
    grind
  have indexBound := row.bound (value := c 2) (lo := 6) (hi := 7) List.mem_cons_self
  have predBound := row.bound (value := predExpr (c 2)) (lo := 15) (hi := 16) (List.mem_cons_of_mem _ List.mem_cons_self)
  have gapBound := row.bound (value := minus (c 17) (c 2)) (lo := 27) (hi := 28) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have positive := Range.lt28 (left := 0) (right := cell r.cur 2) (by decide) indexBound predBound
    (by simp only [predExpr, total]; grind)
  have le : (cell r.cur 2).val ≤ (cell r.cur 17).val := by
    let gap := total params r (minus (c 17) (c 2))
    have gapEq : cell r.cur 2 + gap = cell r.cur 17 := by
      simp only [gap, minus, total]
      grind
    have vals := congrArg Fin.val gapEq
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : (cell r.cur 2).val + gap.val < 2013265921)] at vals
    omega
  have first : cell r.cur 47 = if cell r.cur 2 = 1 then 1 else 0 := by
    have z := zeroTest_sound (params := params) (r := r) (gate := c 0) (x := predExpr (c 2))
      (indicator := 45) (inverse := 46) live (fun p hp =>
        row.zero p (by simp only [prefixRow, List.mem_append]; tauto))
    have gate := row.zero _ (by decide :
      .sub (.mul (c 0) (c 45)) (c 47) ∈ prefixRow.zeros)
    simp only [total, live, Fin.one_mul, predExpr] at gate z
    have same : (-1 : F) + cell r.cur 2 = 0 ↔ cell r.cur 2 = 1 := by grind
    simp only [same] at z
    grind
  have chainEq := equalWords_sound (params := params) (r := r) (gate := c 0) (start := 37)
    (rhs := fun i => c (200 + i)) live (fun p hp => row.zero p (List.mem_append_left _ (List.mem_append_right _ hp)))
  have step := step_logged row (by decide : stepRegister (.row 56) 29 200 (c 0) ∈ prefixRow.requests)
    live compress (by intro n h; contradiction)
  rw [read_row, ← show rowDigest r 37 = rowDigest r 200 from chainEq] at step
  refine ⟨flag.trans on, positive.1, le, rowDigest r 56, step, ?_⟩
  by_cases h : cell r.cur 2 = 1
  · have active := first.trans (ite_eq_left h)
    have headerEq : rowDigest r 56 = rowDigest r 192 :=
      equalWords_sound (params := params) (r := r) (gate := c 47) (start := 56)
        (rhs := fun i => c (192 + i)) active
        (fun p hp => row.zero p (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hp))))
    have sent : ((2, J0.zero ++ countHeader (cell r.cur 17) ++ rowDigest r 192), (1 : F)) ∈ events := by
      have request := row.request (by decide : prefixHeader ∈ prefixRow.requests) active
      simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
        words_eval, total] at request
      exact request
    have call := compress _ _ _ (by decide) rfl rfl sent
    have restore : List.zipWith (· + ·) (rowDigest r 192) J0.zero = rowDigest r 192 := by
      apply List.ext_getElem (by simp [rowDigest, J0.zero])
      intro i _ _
      simp only [List.getElem_zipWith, J0.zero, List.getElem_replicate]
      grind
    rw [restore, ← headerEq] at call
    exact .inl ⟨h, call⟩
  · apply Or.inr
    refine ⟨h, rowDigest r 48, ?_⟩
    have active : total params r (minus (c 0) (c 47)) = 1 := by
      simp [total, minus, live, first, h]
    have sent := row.request (by decide : previousPrefix ∈ prefixRow.requests) active
    simp only [List.map_cons, List.map_append, total, predExpr, words_eval] at sent
    have prevEq : (-1 : F) + cell r.cur 2 = cell r.cur 2 - 1 := by grind
    rw [prevEq] at sent
    exact ⟨sent, by simp [rowDigest], prefix_addresses_lt batch.bounds row active⟩

private theorem absorb_snoc {start endState final block : J0.Digest} {blocks : List J0.Digest}
    (chain : J0.Absorb log start blocks endState)
    (step : (⟨endState, block, final⟩ : J0.Call) ∈ log) :
    J0.Absorb log start (blocks ++ [block]) final := by
  induction chain with
  | done => exact .step step .done
  | step h _ ih => exact .step h (ih step)

/-- Trace the counted prefix to its first row and recover the actual AXSET
header and every compression step, at the common length of the store record. -/
theorem prefix_opening (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (compress : UnitCompressLogged log events) (set : Reads events id len opened digest)
    {chain : J0.Digest} (sent : ReadsPrefix events id index last chain) (width : last.length = 8) :
    ∃ prior : List J0.Digest, prior.length + 1 = index.val ∧
      (prior ++ [last]).Pairwise (· < ·) ∧
      J0.Absorb log J0.zero (countHeader len :: prior ++ [last]) chain := by
  generalize hn : index.val = n
  induction n using Nat.strong_induction_on generalizing index last chain with
  | ind n ih =>
    obtain ⟨_, facts⟩ := prefix_of_read batch inventory order compress set sent width
    obtain ⟨previous, step, first | more⟩ := facts.step
    · obtain ⟨rfl, header⟩ := first
      exact ⟨[], hn, List.pairwise_singleton _ _, .step header (.step step .done)⟩
    · obtain ⟨_, addr, previousRead, addrWidth, lt⟩ := more
      have dec : (index - 1).val = index.val - 1 := by
        have eq : index - 1 = ofNat (index.val - 1) := by
          have add : ofNat (index.val - 1) + 1 = index := by
            apply Fin.ext
            rw [Fin.val_add]
            have small := index.isLt
            change ((index.val - 1) % 2013265921 + 1) % 2013265921 = index.val
            rw [Nat.mod_eq_of_lt (by omega : index.val - 1 < 2013265921),
              Nat.mod_eq_of_lt (by omega : index.val - 1 + 1 < 2013265921)]
            have pos := facts.positive
            omega
          grind
        rw [eq]
        exact Nat.mod_eq_of_lt (by have := index.isLt; omega)
      obtain ⟨prior, length, sorted, chain⟩ := ih (index.val - 1) (by have := facts.positive; omega)
        previousRead addrWidth dec
      refine ⟨prior ++ [addr], ?_, ?_, ?_⟩
      · simp [List.length_append]
        have := facts.positive
        omega
      · apply List.pairwise_append.mpr
        refine ⟨sorted, List.pairwise_singleton _ _, ?_⟩
        intro a mem b lastMem
        cases List.mem_singleton.mp lastMem
        rcases List.mem_append.mp mem with earlier | previous
        · exact lt_trans ((List.pairwise_append.mp sorted).2.2 _ earlier _ List.mem_cons_self) lt
        · cases List.mem_singleton.mp previous
          exact lt
      · simpa only [List.cons_append, List.append_assoc] using absorb_snoc chain step

theorem opened_of_read (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events)
    (read : Reads events id len 1 digest) :
    ∃ addresses, addresses.length = len.val ∧ addresses.Pairwise (· < ·) ∧ Opens log addresses digest := by
  have facts := store_of_read batch inventory read
  by_cases h : len = 0
  · subst len
    rw [facts.openEmpty rfl rfl]
    exact ⟨[], rfl, .nil, setup.empty⟩
  · obtain ⟨last, sent, width⟩ := facts.openNonempty rfl h
    obtain ⟨prior, length, sorted, chain⟩ := prefix_opening batch inventory order compress read sent width
    refine ⟨prior ++ [last], by simpa using length, sorted, ?_⟩
    have size : ofNat (prior ++ [last]).length = len := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, length]
      exact Fin.ext (Nat.mod_eq_of_lt len.isLt)
    simpa only [Opens, size, countHeader, List.cons_append] using chain

/-- The reserved ID binds the logged empty AXSET whether read open or opaque. -/
theorem empty_of_read (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (setup : SetupLogged params log)
    (read : Reads events 0 len opened digest) :
    digest = paramDigest params 352 ∧ Opens log [] digest := by
  have eq := (store_of_read batch inventory read).zeroId rfl
  exact ⟨eq, eq ▸ setup.empty⟩

/-- The reserved empty record has length zero in either store mode. -/
theorem empty_record (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (read : Reads events 0 len opened digest) :
    len = 0 ∧ Opens log [] digest := by
  have empty := (empty_of_read batch inventory setup read).2
  have facts := store_of_read batch inventory read
  refine ⟨?_, empty⟩
  rcases facts.flag with closed | active
  · exact facts.closedLength closed
  · obtain ⟨addresses, length, _, opening⟩ :=
      opened_of_read batch inventory order setup compress (active ▸ read)
    rw [← empty.unique good opening] at length
    exact Fin.ext length.symm

/-- AIR 18 recovers the actual stored digest and its exact singleton
preimage. The result retains the real length and open flag of the lookup. -/
theorem singleton_of_request (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (setup : SetupLogged params log)
    (compress : UnitCompressLogged log events)
    {address : J0.Digest} (sent : ((39, id :: address), (1 : F)) ∈ events) :
    ∃ len opened digest, Reads events id len opened digest ∧ Opens log [address] digest := by
  obtain ⟨r, row, eq⟩ := receive_single batch (by decide : 39 ≠ 2) (Bool.and_eq_true_iff.mp inventory).2 sent
  simp only [singleton, List.map_cons, total, words_eval, List.cons.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have live : cell r.cur 0 = 1 := row.selected
  have read := read_event row (by decide : setRead 1 10 11 12 ∈ singleton.requests) live
  have eq := equalWords_sound (params := params) (r := r) (gate := c 0) (start := 12)
    (rhs := fun i => c (20 + i)) live (fun p hp => row.zero p hp)
  have step := step_logged row
    (by decide : stepRegister (.params 368) 2 20 (c 0) ∈ singleton.requests)
    live compress (fun start h i hi => by
      cases h
      rw [show 368 + 2 * i + 1 = 368 + 1 + 2 * i by omega]
      exact setup.negative i hi)
  have outEq : rowDigest r 12 = rowDigest r 20 := eq
  rw [read_params, ← outEq] at step
  exact ⟨_, _, _, read, .step setup.single (.step step .done)⟩

/-- The only possible opened singleton record has length one and contains
exactly the requested address. A closed record retains the same commitment. -/
theorem singleton_record (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) {address : J0.Digest}
    (sent : ((39, id :: address), (1 : F)) ∈ events)
    (record : Reads events id len opened digest) :
    Opens log [address] digest ∧ (opened = 0 ∧ len = 0 ∨ opened = 1 ∧ len = 1) := by
  obtain ⟨_, _, _, read, opening⟩ := singleton_of_request batch inventory setup compress sent
  obtain ⟨rfl, rfl, rfl⟩ := reads_agree batch inventory order record read
  have facts := store_of_read batch inventory record
  refine ⟨opening, ?_⟩
  rcases facts.flag with closed | active
  · exact .inl ⟨closed, facts.closedLength closed⟩
  · obtain ⟨addresses, length, _, other⟩ := opened_of_read batch inventory order setup compress
      (active ▸ record)
    have same := opening.unique good other
    rw [← same] at length
    exact .inr ⟨active, Fin.ext length.symm⟩

end VLean.K.AxiomSets
