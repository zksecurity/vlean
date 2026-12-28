import Proof.K.Family.Visibility.Inventory
import Proof.K.Family.Visibility.Mentions

/-! Identifiers through the array helpers and the closing rows.

`ClosePi` abstracts one binder at a time and bounds the free variables of each
result by the level of that binder. So a free variable that occurs under an
identifier outside the binder array lies strictly below every binder. -/

set_option autoImplicit false
namespace VLean.K.Family.Visibility
open Swirl Core Expressions
open LevelNorm (Member on eq need)
open Judgment.Application (Store)
open Judgment.Normal (Active record provider_of_request checkBus)
open Fields (entries entries_nil entries_snoc)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-! ## Ordered locals -/

theorem fvb_le_of_mem {xs : List VLean.Expr} {e : VLean.Expr} (mem : e ∈ xs) :
    e.fvb ≤ arrayFvb xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    change e.fvb ≤ max x.fvb (arrayFvb xs)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

theorem local_above {xs : List VLean.Expr} {n : Nat} (order : LocalsAfter xs n) {e : VLean.Expr}
    (mem : e ∈ xs) : ∃ depth A, e = .fvar depth A ∧ n ≤ depth := by
  induction order with
  | locals_after_nil => cases mem
  | locals_after_snoc p a n depth _ lower _ ih =>
    rcases List.mem_append.mp mem with old | new
    · exact ih old
    · exact ⟨depth, a, List.mem_singleton.mp new, lower⟩

/-- Ordered locals are pairwise different expressions. -/
theorem nodup_of_order {xs : List VLean.Expr} {n : Nat} (order : LocalsAfter xs n) : xs.Nodup := by
  induction order with
  | locals_after_nil => exact .nil
  | locals_after_snoc p a n depth ordered _ _ ih =>
    refine List.nodup_append.mpr ⟨ih, List.nodup_singleton _, ?_⟩
    rintro e mem _ last rfl
    obtain rfl := List.mem_singleton.mp last
    have := (fvb_le_of_mem mem).trans ordered
    simp only [VLean.Expr.fvb] at this
    omega

/-! ## Concatenation and application -/

private def concatNil : Member where
  air := 226
  selector := 0
  mult := 100
  bus := 60
  message := [c 5, c 12, c 5]
  zeros := [on 0 (c 13)]
  reads := [record 0 5 12 7]
  splits := []

private def concatSnoc : Member where
  air := 226
  selector := 1
  mult := 101
  bus := 60
  message := [c 5, c 12, c 19]
  zeros := [eq 1 13 (k 1), eq 1 14 (c 26), eq 1 15 (c 40),
    eq 1 20 (k 1), eq 1 21 (c 33), eq 1 22 (c 40)]
  reads := [record 1 5 12 7, record 1 5 19 7, need 1 60 [c 5, c 26, c 33]]
  splits := []

/-- The members above are those of the existing check on bus 60. -/
private theorem concat_members (checked : Judgment.Stuck.checkConcat key = true) :
    checkBus key 60 [concatNil, concatSnoc] = true := checked

/-- Concatenation keeps the entry identifiers. -/
theorem concat_entries (store : Store key params pvs heights traces events d)
    (checked : Judgment.Stuck.checkConcat key = true) {xs ys out : F}
    (sent : ((60, [xs, ys, out]), (1 : F)) ∈ events) :
    entries traces out = entries traces xs ++ entries traces ys := by
  induction rank : ys.val using Nat.strong_induction_on generalizing xs ys out with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch (concat_members checked) (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;>
      simp only [concatNil, concatSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [entries_nil h store (start := 12) (by decide) (h.poly (e := c 13) (by decide)),
        List.append_nil]
    · obtain ⟨lt, right⟩ := entries_snoc h store (start := 12) (prior := 26) (entry := 40)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 26) (by decide))
        (h.column (rhs := c 40) (by decide))
      have joined := (entries_snoc h store (start := 19) (prior := 33) (entry := 40)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 33) (by decide))
        (h.column (rhs := c 40) (by decide))).2
      have prior := ih _ (rank ▸ lt)
        (h.request (bus := 60) (message := [c 5, c 26, c 33]) (by decide)) rfl
      simp only [total] at prior
      rw [right, joined, prior, List.append_assoc]

/-- An application mentions the identifier of every argument. -/
theorem apps_mentions (store : Store key params pvs heights traces events d)
    (checked : Judgment.Grouped.checkApps key = true) {f xs out y : F}
    (sent : ((61, [f, xs, out]), (1 : F)) ∈ events) (mem : y ∈ entries traces xs) :
    Mentions events y out := by
  induction rank : xs.val using Nat.strong_induction_on generalizing f xs out with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ := provider_of_request store.batch checked (by decide) sent
    simp only [Judgment.Grouped.appsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;>
      simp only [Judgment.Grouped.appsNil, Judgment.Grouped.appsSnoc, List.map_cons, List.map_nil,
        total, List.cons.injEq, and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [entries_nil h store (start := 14) (by decide) (h.poly (e := c 15) (by decide))] at mem
      cases mem
    · obtain ⟨lt, snoc⟩ := entries_snoc h store (start := 48) (prior := 32) (entry := 39)
        (by decide) (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 32) (by decide))
        (h.column (rhs := c 39) (by decide))
      have tag : cell r.cur 24 = 4 := h.column (rhs := k 4) (by decide)
      have fn : cell r.cur 25 = cell r.cur 14 := h.column (rhs := c 14) (by decide)
      have arg : cell r.cur 26 = cell r.cur 39 := h.column (rhs := c 39) (by decide)
      have node := (h.expr (start := 23) (by decide)).fields
      rw [snoc, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact .step node (by simp [children, total, tag, fn]) (ih _ (rank ▸ lt)
          (h.request (bus := 61) (message := [c 5, c 32, c 14]) (by decide)) old rfl)
      · exact .step node (by simp [children, tag, arg]) .here

/-! ## Closing -/

/-- Closing over an array abstracts each of its variables. A free variable that
the body mentions under an identifier outside the array lies strictly below
every binder of the array. -/
theorem below_of_close (store : Store key params pvs heights traces events d)
    (checked : checkBus key 62 closeMembers = true) (inv : Abstraction.checkInventory key = true)
    {e xs out y : F} (sent : ((62, [e, xs, out]), (1 : F)) ∈ events) (h : Mentions events y e)
    {level : Nat} {A : VLean.Expr} (var : readExpr d traces y = .fvar level A)
    (absent : y ∉ entries traces xs) :
    ∀ x ∈ entries traces xs, ∃ depth B, readExpr d traces x = .fvar depth B ∧ level < depth := by
  induction rank : xs.val using Nat.strong_induction_on generalizing e xs out with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch checked (by decide) sent
    simp only [closeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;>
      simp only [closeNil, closeSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [entries_nil live store (start := 25) (by decide) (live.poly (e := c 26) (by decide))]
      simp
    · obtain ⟨lt, snoc⟩ := entries_snoc live store (start := 94) (prior := 69) (entry := 85)
        (by decide) (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 69) (by decide))
        (live.column (rhs := c 85) (by decide))
      have single := (entries_snoc live store (start := 25) (prior := 53) (entry := 85)
        (by decide) (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 53) (by decide))
        (live.column (rhs := c 85) (by decide))).2
      rw [entries_nil live store (start := 53) (by decide) (live.poly (e := c 54) (by decide)),
        List.nil_append] at single
      rw [snoc, List.mem_append, List.mem_singleton, not_or] at absent
      have body : Mentions events y (cell r.cur 32) := h.abs store inv var
        (args := cell r.cur 25) (by rw [single]; simpa using absent.2)
        (live.request (bus := 11) (message := [c 44, c 25, c 41, k 0, c 32]) (by decide))
      have binder : ∃ B, readExpr d traces (cell r.cur 85) = .fvar (cell r.cur 41).val B := by
        obtain ⟨row, same, kind, depth, _⟩ :=
          store.read_ctor (live.expr (start := 85) (by decide)).fields
        have tag : cell r.cur 86 = 1 := live.column (rhs := k 1) (by decide)
        have at' : cell r.cur 87 = cell r.cur 41 := live.column (rhs := c 41) (by decide)
        exact ⟨_, by simpa [construct, kind, depth, tag, at'] using same⟩
      have bodySent := (live.expr (start := 32) (by decide)).fields
      have fvb := (store.batch.unit_attributes store.expressions store.agrees bodySent).2.1
      have small := (Arrays.entry_bounds store.batch store.expressions bodySent).2
      have bound : (cell r.cur 38).val ≤ (cell r.cur 41).val :=
        le28 small (live.bound (s := ⟨c 1, c 38 *ₑ k (-1) +ₑ c 41, 101, 102⟩) (by decide) live.live)
          (by simp only [total]; grind)
      have under : level < (cell r.cur 41).val := by
        have := body.fvb_le store
        rw [var, fvb] at this
        simp only [VLean.Expr.fvb, Nat.reduceAdd] at this
        omega
      have tag : cell r.cur 77 = 6 := live.column (rhs := k 6) (by decide)
      have inner : cell r.cur 79 = cell r.cur 32 := live.column (rhs := c 32) (by decide)
      have wrapped : Mentions events y (cell r.cur 76) :=
        .step (live.expr (start := 76) (by decide)).fields (by simp [children, tag, inner]) body
      have rest := ih _ (rank ▸ lt)
        (live.request (bus := 62) (message := [c 76, c 69, c 60]) (by decide)) wrapped absent.1 rfl
      intro x mem
      rw [snoc, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact rest x old
      · obtain ⟨B, eq⟩ := binder
        exact ⟨_, B, eq, under⟩

end VLean.K.Family.Visibility
