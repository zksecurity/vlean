import Proof.K.Judgment.Stuck.Concat
import Proof.K.Judgment.Binders.Stores
import Spec.Rules.InductiveStructural

/-! Three helper buses of the equation checks, all provided by AIR 218.
`CloseLam` (63) abstracts a list of local variables into lambda binders,
`LocalsAfter` (64) orders such a list by depth, and `LamTail` (106) opens
leading lambda binders. No message carries a rank, so requests are read by
induction on the array or on the count.

Rust: `crates/vlean-circuit/src/rule.rs`, `Rule::construction`,
`crates/vlean-circuit/src/rule/family.rs`, `Rule::ordered_locals`, and
`crates/vlean-circuit/src/rule/inductive.rs`, `Rule::binder_tail`. -/

set_option autoImplicit false
namespace VLean.K.Family.Direct
open Swirl Core Expressions
open LevelNorm (Member on eq need natural)
open Judgment.Application (Store)
open Judgment.Normal (Active record previous provider_of_request)
open Judgment.Stuck (array_nil array_snoc)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `lam-nil`: the term 16 has no loose variable, and the array 25 is empty. -/
def closeNil : Member where
  air := 218
  selector := 2
  mult := 105
  bus := 63
  message := [c 16, c 25, c 16]
  zeros := [on 2 (c 26), on 2 (c 21)]
  reads := [record 2 3 16 9, record 2 5 25 7]
  splits := []

/-- `lam-snoc`: the array 94 extends 69 by the variable 85, of depth 41 and
type 16. The body 32 abstracts the variable in the term 44, and the lambda
76 over it is closed over the rest into 60. -/
def closeSnoc : Member where
  air := 218
  selector := 3
  mult := 106
  bus := 63
  message := [c 44, c 94, c 60]
  zeros := [eq 3 95 (k 1), eq 3 96 (c 69), eq 3 97 (c 85), eq 3 86 (k 1), eq 3 87 (c 41),
    eq 3 88 (c 16), on 3 (c 54), eq 3 26 (k 1), eq 3 27 (c 53), eq 3 28 (c 85), eq 3 77 (k 5),
    eq 3 78 (c 16), eq 3 79 (c 32), on 3 (c 49), on 3 (c 65)]
  reads := [record 3 5 25 7, record 3 3 32 9, record 3 3 44 9, record 3 5 53 7, record 3 3 60 9,
    record 3 3 76 9, record 3 3 85 9, record 3 5 94 7, need 3 11 [c 44, c 25, c 41, k 0, c 32],
    need 3 63 [c 76, c 69, c 60]]
  splits := [⟨c 3, c 38 *ₑ k (-1) +ₑ c 41, 101, 102⟩]

/-- `locals-after-nil`. -/
def localsNil : Member where
  air := 218
  selector := 4
  mult := 107
  bus := 64
  message := [c 19, c 16]
  zeros := [on 4 (c 20)]
  reads := [record 4 5 19 7]
  splits := []

/-- `locals-after-snoc`: the array 35 extends 19 by the variable 26 of depth
28, which lies above the bound 16 and above every variable of the prefix. -/
def localsSnoc : Member where
  air := 218
  selector := 5
  mult := 108
  bus := 64
  message := [c 35, c 16]
  zeros := [eq 5 36 (k 1), eq 5 37 (c 19), eq 5 38 (c 26), eq 5 27 (k 1)]
  reads := [record 5 5 19 7, record 5 3 26 9, record 5 5 35 7, need 5 64 [c 19, c 16]]
  splits := [natural 5 16, ⟨c 5, c 25 *ₑ k (-1) +ₑ c 28, 42, 43⟩,
    ⟨c 5, c 16 *ₑ k (-1) +ₑ c 28, 44, 45⟩]

/-- `lam-tail-nil`. -/
def tailNil : Member where
  air := 218
  selector := 14
  mult := 117
  bus := 106
  message := [c 16, k 0, c 16]
  zeros := []
  reads := []
  splits := []

/-- `lam-tail-step`: the lambda 28 has the body 16. -/
def tailStep : Member where
  air := 218
  selector := 15
  mult := 118
  bus := 106
  message := [c 28, c 25, c 37]
  zeros := [eq 15 29 (k 5), eq 15 31 (c 16)]
  reads := [record 15 3 28 9, need 15 106 [c 16, previous 25, c 37]]
  splits := [⟨c 15, previous 25, 46, 47⟩]

/-- The helpers' providers are exactly these six rows. -/
def checkHelpers (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 63 [closeNil, closeSnoc] &&
  Judgment.Normal.checkBus key 64 [localsNil, localsSnoc] &&
  Judgment.Normal.checkBus key 106 [tailNil, tailStep]

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : Member}

private theorem lam_read (store : Store key params pvs heights traces events d)
    {start : Nat} (h : Active params events m r) (mem : record m.selector 3 start 9 ∈ m.reads)
    (tag : cell r.cur (start + 1) = 5) :
    readExpr d traces (cell r.cur start) =
      .lam (readExpr d traces (cell r.cur (start + 2))) (readExpr d traces (cell r.cur (start + 3))) := by
  obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor (h.expr mem).fields
  simpa [construct, ht, hx, hy, tag] using eq

private theorem fvar_read (store : Store key params pvs heights traces events d)
    {start : Nat} (h : Active params events m r) (mem : record m.selector 3 start 9 ∈ m.reads)
    (tag : cell r.cur (start + 1) = 1) :
    readExpr d traces (cell r.cur start) =
      .fvar (cell r.cur (start + 2)).val (readExpr d traces (cell r.cur (start + 3))) := by
  obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor (h.expr mem).fields
  simpa [construct, ht, hx, hy, tag] using eq

private theorem closed_read (store : Store key params pvs heights traces events d)
    {start : Nat} (h : Active params events m r) (mem : record m.selector 3 start 9 ∈ m.reads)
    (zero : cell r.cur (start + 5) = 0) : (readExpr d traces (cell r.cur start)).lbr = 0 := by
  rw [store.lbr (h.expr mem), zero]
  rfl

/-- Requests on bus 63: a closed term, a list of local variables, and the
lambda over them. -/
theorem closeLam_of_request (store : Store key params pvs heights traces events d)
    (checked : checkHelpers key = true) (abs : Judgment.Binders.ReadsAbs d traces events)
    {e xs out : F} (sent : ((63, [e, xs, out]), (1 : F)) ∈ events) :
    CloseLam Abs (readExpr d traces e) (Arrays.readArray d traces xs) (readExpr d traces out) := by
  have bus := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  induction size : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
    generalizing e xs out with
  | ind _ ih =>
    obtain ⟨m, hm, r, h, payload⟩ := provider_of_request store.batch bus (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [closeNil, closeSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [array_nil h store (start := 25) (by decide) (h.poly (e := c 26) (by decide))]
      exact .close_lam_nil _ (closed_read store h (start := 16) (by decide)
        (h.poly (e := c 21) (by decide)))
    · have binders := array_snoc h store (start := 94) (prior := 69) (entry := 85) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 69) (by decide))
        (h.column (rhs := c 85) (by decide))
      have nil := array_nil h store (start := 53) (by decide) (h.poly (e := c 54) (by decide))
      have single := array_snoc h store (start := 25) (prior := 53) (entry := 85) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 53) (by decide))
        (h.column (rhs := c 85) (by decide))
      have var := fvar_read store h (start := 85) (by decide) (h.column (rhs := k 1) (by decide))
      have depth : cell r.cur 87 = cell r.cur 41 := h.column (rhs := c 41) (by decide)
      have type : cell r.cur 88 = cell r.cur 16 := h.column (rhs := c 16) (by decide)
      have lam := lam_read store h (start := 76) (by decide) (h.column (rhs := k 5) (by decide))
      have domain : cell r.cur 78 = cell r.cur 16 := h.column (rhs := c 16) (by decide)
      have body : cell r.cur 79 = cell r.cur 32 := h.column (rhs := c 32) (by decide)
      simp only [Nat.reduceAdd, depth, type] at var
      simp only [Nat.reduceAdd, domain, body] at lam
      rw [nil, List.nil_append, var] at single
      have opened := abs (h.request (message := [c 44, c 25, c 41, k 0, c 32]) (by decide))
      simp only [total, single] at opened
      have bodySent := (h.expr (start := 32) (by decide)).fields
      have fvb := (store.batch.unit_attributes store.expressions store.agrees bodySent).2.1
      have bound := (Arrays.entry_bounds store.batch store.expressions bodySent).2
      have diff := h.bound (s := ⟨c 3, c 38 *ₑ k (-1) +ₑ c 41, 101, 102⟩) (by decide) h.live
      have below : (cell r.cur 38).val ≤ (cell r.cur 41).val :=
        le28 bound diff (by simp only [total]; grind)
      have smaller : (Arrays.readArray d traces (cell r.cur 69)).length <
          (Arrays.readArray d traces (cell r.cur 94)).length := by simp [binders]
      have rest := ih _ (size ▸ smaller)
        (h.request (message := [c 76, c 69, c 60]) (by decide)) rfl
      simp only [total, lam] at rest
      rw [binders, var]
      exact .close_lam_snoc _ _ _ _ _ _ (fvb ▸ below) opened rest
        (closed_read store h (start := 44) (by decide) (h.poly (e := c 49) (by decide)))
        (closed_read store h (start := 60) (by decide) (h.poly (e := c 65) (by decide)))

/-- Requests on bus 64: a list of local variables of increasing depth. -/
theorem localsAfter_of_request (store : Store key params pvs heights traces events d)
    (checked : checkHelpers key = true) {xs bound : F}
    (sent : ((64, [xs, bound]), (1 : F)) ∈ events) :
    LocalsAfter (Arrays.readArray d traces xs) bound.val := by
  have bus := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  induction size : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
    generalizing xs bound with
  | ind _ ih =>
    obtain ⟨m, hm, r, h, payload⟩ := provider_of_request store.batch bus (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [localsNil, localsSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl⟩ := payload
    · rw [array_nil h store (start := 19) (by decide) (h.poly (e := c 20) (by decide))]
      exact .locals_after_nil _
    · have binders := array_snoc h store (start := 35) (prior := 19) (entry := 26) (by decide)
        (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 19) (by decide))
        (h.column (rhs := c 26) (by decide))
      have var := fvar_read store h (start := 26) (by decide) (h.column (rhs := k 1) (by decide))
      have priorSent : ((5, [cell r.cur 19, cell r.cur 20, cell r.cur 21, cell r.cur 22,
          cell r.cur 23, cell r.cur 24, cell r.cur 25]), (1 : F)) ∈ events :=
        h.record (bus := 5) (start := 19) (width := 7) (by decide)
      have attributes := (Arrays.expression_array store.batch store.expressions store.arrays
        store.agrees priorSent).2.2.1
      have ordered : (cell r.cur 25).val ≤ (cell r.cur 28).val :=
        le28 attributes.fvb_lt
          (h.bound (s := ⟨c 5, c 25 *ₑ k (-1) +ₑ c 28, 42, 43⟩) (by decide) h.live)
          (by simp only [total]; grind)
      have lower : (cell r.cur 16).val ≤ (cell r.cur 28).val :=
        le28 (h.natBound (col := 16) (by decide))
          (h.bound (s := ⟨c 5, c 16 *ₑ k (-1) +ₑ c 28, 44, 45⟩) (by decide) h.live)
          (by simp only [total]; grind)
      have smaller : (Arrays.readArray d traces (cell r.cur 19)).length <
          (Arrays.readArray d traces (cell r.cur 35)).length := by simp [binders]
      have rest := ih _ (size ▸ smaller)
        (h.request (message := [c 19, c 16]) (by decide)) rfl
      rw [binders, var]
      exact .locals_after_snoc _ _ _ _ (le_of_eq_of_le attributes.fvb_eq ordered) lower rest

/-- Requests on bus 106: a term, a number of leading lambda binders, and
what is below them. -/
theorem lamTail_of_request (store : Store key params pvs heights traces events d)
    (checked : checkHelpers key = true) {t count tail : F}
    (sent : ((106, [t, count, tail]), (1 : F)) ∈ events) :
    LamTail (readExpr d traces t) count.val (readExpr d traces tail) := by
  have bus := (Bool.and_eq_true_iff.mp checked).2
  induction size : count.val using Nat.strong_induction_on generalizing t count tail with
  | ind _ ih =>
    subst size
    obtain ⟨m, hm, r, h, payload⟩ := provider_of_request store.batch bus (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [tailNil, tailStep, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · exact .lam_tail_nil _
    · have shape := lam_read store h (start := 28) (by decide) (h.column (rhs := k 5) (by decide))
      have inner : cell r.cur 31 = cell r.cur 16 := h.column (rhs := c 16) (by decide)
      have positive : (-1 + cell r.cur 25).val < 2 ^ 28 :=
        h.bound (s := ⟨c 15, previous 25, 46, 47⟩) (by decide) h.live
      have pred : (cell r.cur 25).val = (-1 + cell r.cur 25).val + 1 := by
        have next := valAddOne positive
        rwa [show (1 : F) + (-1 + cell r.cur 25) = cell r.cur 25 by grind] at next
      have child : ((106, [cell r.cur 16, -1 + cell r.cur 25, cell r.cur 37]), (1 : F)) ∈ events :=
        h.request (message := [c 16, previous 25, c 37]) (by decide)
      have rest := ih _ (by omega) child rfl
      simp only [Nat.reduceAdd, inner] at shape
      rw [shape, pred]
      exact .lam_tail_step _ _ _ _ rest

end VLean.K.Family.Direct
