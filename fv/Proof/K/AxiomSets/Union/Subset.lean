import Proof.K.AxiomSets.Union.Prefix

/-! The subset bus carries a count. At positive counts the row checks one
member and requests the predecessor. At count zero the row terminates. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Union

open Swirl LevelMax Expressions ExportCore

local notation "c" => Swirl.Expr.cur

def AxiomSubset (events : List Event) (source a b d count : F) : Prop :=
  ((37, [source, a, b, d, count]), (1 : F)) ∈ events

def MemberBound (events : List Event) (id : F) (bound : List J0.Digest) : Prop :=
  ∀ address, AxiomMember events id address → address ∈ bound

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {source a b d count : F}

theorem subset_step (batch : Batch key params pvs heights traces events)
    (inv : checkRequests key = true)
    (sent : AxiomSubset events source a b d count) (nonzero : count ≠ 0) :
    ∃ address chain, address.length = 8 ∧ ReadsPrefix events source count address chain ∧
      (AxiomMember events a address ∨ AxiomMember events b address ∨ AxiomMember events d address) ∧
      AxiomSubset events source a b d (count - 1) := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inv).1).2
  obtain ⟨r, row, eq⟩ := receive_single batch (by decide : 37 ≠ 2) inv sent
  simp only [subsetRow, List.map_cons, List.map_nil, total, List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := eq
  have live : cell r.cur 0 = 1 := row.selected
  have test := zeroTest_sound (params := params) (r := r) (gate := c 0) (x := c 5)
    (indicator := 8) (inverse := 9) live
    (fun p hp => row.zero p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))))
  have more : cell r.cur 10 = 1 := by
    have eq := row.zero _ (by decide :
      .sub (.mul (c 0) (minus (.lit 1) (c 8))) (c 10) ∈ subsetRow.zeros)
    simp only [total, nonzero, ite_false] at test
    simp only [total, minus, live, test] at eq
    grind
  have bit {i : Nat} (listed : choiceFlag i ∈ subsetRow.zeros) :
      cell r.cur (27 + i) = 0 ∨ cell r.cur (27 + i) = 1 := by
    have h := row.zero _ listed
    simp only [choiceFlag, total, live, Fin.one_mul, predExpr, babyBear_mul_eq_zero] at h
    grind
  have gate {i : Nat} (listed : choiceGate i ∈ subsetRow.zeros)
      (selected : cell r.cur (27 + i) = 1) : cell r.cur (30 + i) = 1 := by
    have h := row.zero _ listed
    simp only [choiceGate, total, live, selected, Fin.one_mul] at h
    grind
  have here := row.request (by decide : subsetPrefix ∈ subsetRow.requests) more
  have next := row.request (by decide : previousSubset ∈ subsetRow.requests) more
  simp only [List.map_cons, List.map_append, total, words_eval] at here
  simp only [List.map_cons, List.map_nil, total, predExpr] at next
  rw [show (-1 : F) + cell r.cur 5 = cell r.cur 5 - 1 by grind] at next
  refine ⟨rowDigest r 11, rowDigest r 19, by simp [rowDigest], here, ?_, next⟩
  have picks := row.zero _ (by decide : choiceSum ∈ subsetRow.zeros)
  simp only [choiceSum, total, live, Fin.one_mul, more] at picks
  rcases bit (i := 0) (by decide) with noA | yesA
  · rcases bit (i := 1) (by decide) with noB | yesB
    · have yesD : cell r.cur (27 + 2) = 1 := by
        change cell r.cur 27 = 0 at noA
        change cell r.cur 28 = 0 at noB
        rw [noA, noB] at picks
        change cell r.cur 29 = 1
        grind
      have request := row.request (by decide : memberRead 4 32 ∈ subsetRow.requests)
        (gate (i := 2) (by decide) yesD)
      exact .inr (.inr (by simpa only [AxiomMember, memberRead, List.map_cons, total, words_eval] using request))
    · have request := row.request (by decide : memberRead 3 31 ∈ subsetRow.requests)
        (gate (i := 1) (by decide) yesB)
      exact .inr (.inl (by simpa only [AxiomMember, memberRead, List.map_cons, total, words_eval] using request))
  · have request := row.request (by decide : memberRead 2 30 ∈ subsetRow.requests)
      (gate (i := 0) (by decide) yesA)
    exact .inl (by simpa only [AxiomMember, memberRead, List.map_cons, total, words_eval] using request)

private theorem source_record_of_prefix {index : F} {address chain : J0.Digest}
    (batch : Batch key params pvs heights traces events) (inventory : checkInventory key = true)
    (read : ReadsPrefix events source index address chain) :
    ∃ len digest, Reads events source len 1 digest := by
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inventory).1).2
  obtain ⟨r, row, eq⟩ := receive_single batch (by decide : 35 ≠ 2) inv read
  simp only [prefixRow, List.map_cons, List.map_append, total, words_eval] at eq
  have idEq := (List.cons.inj eq).1
  have live : cell r.cur 0 = 1 := row.selected
  have record := read_event row (by decide : setRead 1 17 18 19 ∈ prefixRow.requests) live
  have opened : cell r.cur 18 = 1 := by
    have z := row.gated (poly := .sub (c 18) (.lit 1)) (by decide)
    simp only [total] at z
    grind
  rw [opened, ← idEq] at record
  exact ⟨_, _, record⟩

/-- The positive-count request covers the actual source prefix. The
absorption starts with the full store length, as in the prefix AIR. -/
theorem subset_prefix {len flag : F} {digest last chain : J0.Digest}
    {bound : List J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : checkPrefixOrder key = true) (requests : checkRequests key = true)
    (compress : UnitCompressLogged log events)
    (read : Reads events source len flag digest)
    (top : ReadsPrefix events source count last chain) (width : last.length = 8)
    (sent : AxiomSubset events source a b d count)
    (ha : MemberBound events a bound) (hb : MemberBound events b bound)
    (hd : MemberBound events d bound) :
    ∃ addresses : List J0.Digest, addresses.length = count.val ∧ addresses ⊆ bound ∧
      J0.Absorb log J0.zero ((80 :: len :: List.replicate 6 0) :: addresses) chain := by
  generalize hn : count.val = n
  induction n using Nat.strong_induction_on generalizing count last chain with
  | ind n ih =>
    obtain ⟨_, facts⟩ := prefix_of_read batch inventory order compress read top width
    have nonzero : count ≠ 0 := by
      intro h
      have positive := facts.positive
      rw [h] at positive
      exact (by omega : False)
    obtain ⟨last', chain', width', prefix', choice, next⟩ := subset_step batch requests sent nonzero
    obtain ⟨rfl, _⟩ := prefix_reads_agree batch inventory prefixOrder top width prefix' width'
    have inside : last ∈ bound := by
      rcases choice with h | h | h
      · exact ha _ h
      · exact hb _ h
      · exact hd _ h
    obtain ⟨previous, step, first | more⟩ := facts.step
    · obtain ⟨rfl, header⟩ := first
      refine ⟨[last], hn, ?_, .step header (.step step .done)⟩
      intro x mem
      cases List.mem_singleton.mp mem
      exact inside
    · obtain ⟨_, prior, previousRead, priorWidth, _⟩ := more
      have dec := pred_val facts.positive
      obtain ⟨addresses, length, covered, opening⟩ :=
        ih (count - 1).val (by have := facts.positive; omega) previousRead priorWidth next rfl
      refine ⟨addresses ++ [last], ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        have := facts.positive
        omega
      · intro x mem
        rcases List.mem_append.mp mem with mem | mem
        · exact covered mem
        · cases List.mem_singleton.mp mem
          exact inside
      · simpa only [List.cons_append] using absorb_snoc opening step

/-- A request for the full length of an open record gives a logged source
opening contained in any common bound on the three destination members. -/
theorem subset_of_request {digest : J0.Digest} {bound : List J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : checkPrefixOrder key = true) (requests : checkRequests key = true)
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log)
    (read : Reads events source count 1 digest) (sent : AxiomSubset events source a b d count)
    (ha : MemberBound events a bound) (hb : MemberBound events b bound)
    (hd : MemberBound events d bound) :
    ∃ addresses : List J0.Digest, Opens log addresses digest ∧ addresses.Pairwise (· < ·) ∧
      addresses ⊆ bound := by
  obtain ⟨addresses, size, sorted, opening⟩ :=
    opened_of_read batch inventory order setup compress read
  refine ⟨addresses, opening, sorted, ?_⟩
  by_cases zero : count = 0
  · have empty : addresses = [] := List.length_eq_zero_iff.mp (by simpa [zero] using size)
    simp [empty]
  · obtain ⟨last, top, width⟩ := (store_of_read batch inventory read).openNonempty rfl zero
    obtain ⟨covered, length, sub, chain⟩ :=
      subset_prefix batch inventory order prefixOrder requests compress read top width sent ha hb hd
    have len : ofNat covered.length = count := by
      rw [length]
      exact Fin.ext (Nat.mod_eq_of_lt count.isLt)
    have actual : Opens log covered digest := by simpa only [Opens, len] using chain
    rwa [opening.unique good actual]

/-- An empty reserved ID never answers a member request, regardless of its
store flag or whether the caller already has a read of that ID. -/
theorem empty_member_bound {bound : List J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : checkPrefixOrder key = true) (requests : checkRequests key = true)
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) : MemberBound events 0 bound := by
  intro address sent
  obtain ⟨_, _, addresses, read, opening, mem⟩ :=
    member_of_request batch inventory order prefixOrder requests compress sent
  rw [opening.unique good (empty_of_read batch inventory setup read).2] at mem
  exact (List.not_mem_nil mem).elim

/-- Backwards semantics of a full-length subset request with one upper set.
The upper set can use either store flag if its commitment is already open. -/
theorem subset_below_of_request {len flag : F} {digest upper : J0.Digest}
    {bound : List J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : checkPrefixOrder key = true) (requests : checkRequests key = true)
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (upperRead : Reads events a len flag upper)
    (opening : Opens log bound upper) (read : Reads events source count 1 digest)
    (sent : AxiomSubset events source a 0 0 count) :
    ∃ addresses : List J0.Digest, Opens log addresses digest ∧ addresses.Pairwise (· < ·) ∧
      addresses ⊆ bound := by
  have empty : MemberBound events 0 bound :=
    empty_member_bound batch inventory order prefixOrder requests setup compress good
  exact subset_of_request batch inventory order prefixOrder requests setup compress good read sent
    (fun _ => member_of_opening batch inventory order prefixOrder requests compress good upperRead opening)
    empty empty

/-- A positive-count request supplies its own source read. It certifies
the requested prefix and, at the full store length, the source commitment.
The zero-count AIR has no source read, so this conclusion uses positivity. -/
theorem positive_subset_below_of_request {upperLen flag : F} {upper : J0.Digest}
    {bound : List J0.Digest}
    (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : checkPrefixOrder key = true) (requests : checkRequests key = true)
    (setup : SetupLogged params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (upperRead : Reads events a upperLen flag upper)
    (opening : Opens log bound upper) (sent : AxiomSubset events source a 0 0 count)
    (nonzero : count ≠ 0) :
    ∃ len digest, Reads events source len 1 digest ∧ count.val ≤ len.val ∧
      (∃ prefixAddresses chain, prefixAddresses.length = count.val ∧ prefixAddresses ⊆ bound ∧
        J0.Absorb log J0.zero ((80 :: len :: List.replicate 6 0) :: prefixAddresses) chain) ∧
      (count = len → ∃ addresses, Opens log addresses digest ∧ addresses.Pairwise (· < ·) ∧
        addresses ⊆ bound) := by
  obtain ⟨last, chain, width, top, _, _⟩ := subset_step batch requests sent nonzero
  obtain ⟨len, digest, read⟩ := source_record_of_prefix batch inventory top
  have empty : MemberBound events 0 bound :=
    empty_member_bound batch inventory order prefixOrder requests setup compress good
  have upperBound : MemberBound events a bound := fun _ =>
    member_of_opening batch inventory order prefixOrder requests compress good upperRead opening
  have facts := (prefix_of_read batch inventory order compress read top width).2
  obtain ⟨addresses, length, sub, absorbed⟩ :=
    subset_prefix batch inventory order prefixOrder requests compress read top width sent upperBound empty empty
  refine ⟨len, digest, read, facts.leLength, ⟨addresses, chain, length, sub, absorbed⟩, ?_⟩
  intro full
  exact subset_below_of_request batch inventory order prefixOrder requests setup compress good
    upperRead opening (full.symm ▸ read) sent

end VLean.K.AxiomSets.Union
