import Proof.K.Judgment.StringRules.Constants

/-! The ParameterPairs providers, AIRs 181 and 182, `Rule::parameter_pairs`
of `crates/vlean-circuit/src/rule/structure.rs`. A request
`[left, right, rank]` on bus 156 says that the two arrays have the same
length and that the entries at each position are the same stored term or
are compared below `rank`. A snoc row requests the pairs of the two prior
arrays at a smaller rank, so a request is read by induction on its rank.
The certificate rows of `red-iota-string` send these requests. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record tagTests)
open Stuck (child complement)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `parameter-pairs-nil`. Fields: the left array 1, the right array 8 and
the rank 15. Both arrays are empty. -/
def pairsNil : Member where
  air := 181
  selector := 0
  mult := 20
  grouped := false
  bus := 156
  message := [c 1, c 8, c 15]
  zeros := [on 0 (c 2), on 0 (c 9)]
  reads := [record 0 5 1 7, record 0 5 8 7]
  splits := [natural 0 15]

/-- The difference of the last entries of a snoc row. -/
def pairsDifference : Swirl.Expr := c 1 +ₑ c 24 *ₑ k (-1)

/-- `parameter-pairs-snoc`. Fields: the last left entry 1, the prior left
array 10, the left array 17, the last right entry 24, the prior right array
33, the right array 40, the rank 47, the rank of the prior pairs 52, the
indicator 55 that the last entries are the same stored term, the gate 57 of
their comparison and the rank 58 of that comparison. -/
def pairsSnoc : Member where
  air := 182
  selector := 0
  mult := 61
  grouped := false
  bus := 156
  message := [c 17, c 40, c 47]
  zeros := [eq 0 18 (k 1), eq 0 19 (c 10), eq 0 20 (c 1), eq 0 41 (k 1), eq 0 42 (c 33),
    eq 0 43 (c 24), c 0 *ₑ complement 55 -ₑ c 57] ++ tagTests 0 pairsDifference 55 56
  reads := [record 0 5 17 7, record 0 5 40 7, need 0 156 [c 10, c 33, c 52],
    need 57 21 [c 1, c 24, k 0, c 58]]
  splits := [natural 0 47, child (c 0) 47 52, child (c 57) 47 58]

/-- Every interaction on bus 156 is a request with a bit count or the
provider of one of the two rows, and both rows have the listed layout. -/
def checkPairs (key : OracleCircuit) : Bool := Normal.checkBus key 156 [pairsNil, pairsSnoc]

#guard Generated.candidateCircuit.any checkPairs

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- The pairs extend at the end, as the rows do. -/
theorem pairs_snoc {related : VLean.Expr → VLean.Expr → Prop} {xs ys : List VLean.Expr}
    {x y : VLean.Expr} (prior : Recursive.ParameterPairs related xs ys)
    (last : x ≠ y → related x y) : Recursive.ParameterPairs related (xs ++ [x]) (ys ++ [y]) := by
  induction prior with
  | nil => exact .cons last .nil
  | cons head _ rest => exact .cons head rest

/-- Paired arrays have the same length. -/
theorem pairs_length {related : VLean.Expr → VLean.Expr → Prop} {xs ys : List VLean.Expr}
    (pairs : Recursive.ParameterPairs related xs ys) : xs.length = ys.length := by
  induction pairs with
  | nil => rfl
  | cons _ _ rest => rw [List.length_cons, List.length_cons, rest]

/-- The rank of a ParameterPairs request is a 28-bit natural. -/
theorem pairsRank (batch : Batch key params pvs heights traces events)
    (inventory : checkPairs key = true) {xs ys rank : F}
    (sent : ((156, [xs, ys, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request batch inventory (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [pairsNil, pairsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at payload <;>
    obtain ⟨_, _, rfl⟩ := payload <;>
    exact h.natBound (by decide)

/-- The last entries of a snoc row are the same term, or the row requests
their comparison below its rank. -/
private theorem last_pair (h : Active params events pairsSnoc r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 47).val) :
    readExpr d traces (cell r.cur 1) ≠ readExpr d traces (cell r.cur 24) →
      ∃ mode, DefEq Γ.1 Γ.2 (readExpr d traces (cell r.cur 1))
        (readExpr d traces (cell r.cur 24)) mode := by
  intro different
  have live : cell r.cur 0 = 1 := h.live
  have ids : cell r.cur 1 ≠ cell r.cur 24 :=
    fun same => different (congrArg (readExpr d traces) same)
  have nz : total params r pairsDifference ≠ 0 := by
    simp only [pairsDifference, total]
    grind
  have indicator := h.test (value := pairsDifference) (bit := 55) (inverse := 56) (by decide)
  rw [ite_eq_right nz] at indicator
  have gate : cell r.cur 57 = 1 := by
    have z := h.zero (e := c 0 *ₑ complement 55 -ₑ c 57) (by decide)
    simp only [complement, total, live, indicator] at z
    grind
  have sent : ((21, [cell r.cur 1, cell r.cur 24, 0, cell r.cur 58]), (1 : F)) ∈ events := by
    simpa only [need, emit, List.map_cons, List.map_nil, total, gate] using
      h.send (it := need 57 21 [c 1, c 24, k 0, c 58]) (by decide)
  obtain ⟨bound, supplies⟩ := routing.ranked (bus := 21)
    (pre := [cell r.cur 1, cell r.cur 24, 0]) (by decide) sent
  have lt : (cell r.cur 58).val < (cell r.cur 47).val :=
    Stuck.smaller h (gate := c 57) (parent := 47) (rank := 58) (by decide) (by decide) gate bound
  exact ⟨false, ih.defeq (mode := false) lt supplies⟩

/-- The meaning of a ParameterPairs request at a rank within the limit. -/
theorem pairs_of_request (inventory : checkPairs key = true)
    (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events) {limit : Nat}
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ limit)
    {xs ys rank : F} (sent : ((156, [xs, ys, rank]), (1 : F)) ∈ events)
    (le : rank.val ≤ limit) :
    Recursive.ParameterPairs (fun x y => ∃ mode, DefEq Γ.1 Γ.2 x y mode)
      (Arrays.readArray d traces xs) (Arrays.readArray d traces ys) := by
  induction n : rank.val using Nat.strong_induction_on generalizing xs ys rank with
  | _ n step =>
    obtain ⟨m, hm, r, h, payload⟩ :=
      Normal.provider_of_request store.batch inventory (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp only [pairsNil, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      rw [Stuck.array_nil h store (start := 1) (by decide) (h.poly (e := c 2) (by decide)),
        Stuck.array_nil h store (start := 8) (by decide) (h.poly (e := c 9) (by decide))]
      exact .nil
    · simp only [pairsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      have left := Stuck.array_snoc h store (start := 17) (prior := 10) (entry := 1) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 10) (by decide))
        (h.column (rhs := c 1) (by decide))
      have right := Stuck.array_snoc h store (start := 40) (prior := 33) (entry := 24)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 33) (by decide))
        (h.column (rhs := c 24) (by decide))
      have priorSent : ((156, [cell r.cur 10, cell r.cur 33, cell r.cur 52]), (1 : F)) ∈
          events := by
        simpa only [List.map_cons, List.map_nil, total] using
          h.request (bus := 156) (message := [c 10, c 33, c 52]) (by decide)
      have lt : (cell r.cur 52).val < (cell r.cur 47).val :=
        Stuck.smaller h (gate := c 0) (parent := 47) (rank := 52) (by decide) (by decide) h.live
          (pairsRank store.batch inventory priorSent)
      have prior := step _ (n ▸ lt) priorSent (lt.le.trans le) rfl
      rw [left, right]
      exact pairs_snoc prior (last_pair h routing (below_mono ih le))

end VLean.K.Judgment.StringRules
