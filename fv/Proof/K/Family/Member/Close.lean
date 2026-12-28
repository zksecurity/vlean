import Proof.K.Family.Member.Inventory
import Proof.K.Family.Tele.Opening
import Proof.K.Judgment.Binders.Stores

/-! Closing a term over a list of local variables, bus 62, and two facts
about lists of local variables that the recursor's type needs: a term is
closed over a concatenation in two steps, and ordered lists are concatenated
when the second lies above the first. -/

set_option autoImplicit false
namespace VLean.K.Family.Member
open Swirl Core Expressions
open LevelNorm (on eq need)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Judgment.Stuck (array_nil array_snoc)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {m : LevelNorm.Member}

theorem fvar_read (store : Store key params pvs heights traces events d) {start : Nat}
    (h : Active params events m r) (mem : Nested.Apps.exprRecord m.selector start ∈ m.reads)
    (tag : cell r.cur (start + 1) = 1) :
    readExpr d traces (cell r.cur start) =
      .fvar (cell r.cur (start + 2)).val (readExpr d traces (cell r.cur (start + 3))) := by
  obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor (h.expr mem).fields
  simpa [construct, ht, hx, hy, tag] using eq

private theorem closed_read (store : Store key params pvs heights traces events d) {start : Nat}
    (h : Active params events m r) (mem : Nested.Apps.exprRecord m.selector start ∈ m.reads)
    (zero : cell r.cur (start + 5) = 0) : (readExpr d traces (cell r.cur start)).lbr = 0 := by
  rw [store.lbr (h.expr mem), zero]
  rfl

/-- Requests on bus 62: a closed term, a list of local variables, and the
product over them. -/
theorem closePi_of_request (store : Store key params pvs heights traces events d)
    (checked : checkClose key = true) (abs : Judgment.Binders.ReadsAbs d traces events)
    {e xs out : F} (sent : ((62, [e, xs, out]), (1 : F)) ∈ events) :
    ClosePi Abs (readExpr d traces e) (Arrays.readArray d traces xs) (readExpr d traces out) := by
  induction size : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
    generalizing e xs out with
  | ind _ ih =>
    obtain ⟨m, hm, r, h, payload⟩ := provider_of_request store.batch checked (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp only [closeNil, closeSnoc, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at payload <;>
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · rw [array_nil h store (start := 25) (by decide) (h.poly (e := c 26) (by decide))]
      exact .close_pi_nil _ (closed_read store h (start := 16) (by decide)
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
      have pi := store.pi (h.expr (start := 76) (by decide)).fields (h.column (rhs := k 6) (by decide))
      have domain : cell r.cur 78 = cell r.cur 16 := h.column (rhs := c 16) (by decide)
      have body : cell r.cur 79 = cell r.cur 32 := h.column (rhs := c 32) (by decide)
      simp only [Nat.reduceAdd, depth, type] at var
      simp only [Nat.reduceAdd, domain, body] at pi
      rw [nil, List.nil_append, var] at single
      have opened := abs (h.request (message := [c 44, c 25, c 41, k 0, c 32]) (by decide))
      simp only [total, single] at opened
      have bodySent := (h.expr (start := 32) (by decide)).fields
      have fvb := (store.batch.unit_attributes store.expressions store.agrees bodySent).2.1
      have bound := (Arrays.entry_bounds store.batch store.expressions bodySent).2
      have diff := h.bound (s := ⟨c 1, c 38 *ₑ k (-1) +ₑ c 41, 101, 102⟩) (by decide) h.live
      have below : (cell r.cur 38).val ≤ (cell r.cur 41).val :=
        le28 bound diff (by simp only [total]; grind)
      have smaller : (Arrays.readArray d traces (cell r.cur 69)).length <
          (Arrays.readArray d traces (cell r.cur 94)).length := by simp [binders]
      have rest := ih _ (size ▸ smaller)
        (h.request (message := [c 76, c 69, c 60]) (by decide)) rfl
      simp only [total, pi] at rest
      rw [binders, var]
      exact .close_pi_snoc _ _ _ _ _ _ (fvb ▸ below) opened rest
        (closed_read store h (start := 44) (by decide) (h.poly (e := c 49) (by decide)))
        (closed_read store h (start := 60) (by decide) (h.poly (e := c 65) (by decide)))

/-! ### Concatenations -/

theorem closePi_closed {abs : Expr → List Expr → Nat → Nat → Expr → Prop} {e out : Expr}
    {xs : List Expr} (h : ClosePi abs e xs out) : out.lbr = 0 := by
  cases h with
  | close_pi_nil closed => assumption
  | close_pi_snoc => assumption

/-- Closing over `ys` and then over `xs` closes over `xs ++ ys`. -/
theorem closePi_append {abs : Expr → List Expr → Nat → Nat → Expr → Prop} {e mid out : Expr}
    {xs ys : List Expr} (inner : ClosePi abs e ys mid) (outer : ClosePi abs mid xs out) :
    ClosePi abs e (xs ++ ys) out := by
  induction inner with
  | close_pi_nil => simpa using outer
  | close_pi_snoc e ty body mid d p bound abstracted _ src _ ih =>
    rw [← List.append_assoc]
    exact .close_pi_snoc _ _ _ _ _ _ bound abstracted (ih outer) src (closePi_closed outer)

theorem arrayFvb_concat (xs ys : List Expr) :
    arrayFvb (xs ++ ys) = max (arrayFvb xs) (arrayFvb ys) := by
  induction ys using List.reverseRecOn with
  | nil => simp [arrayFvb]
  | append_singleton ys y ih =>
    rw [← List.append_assoc, Tele.arrayFvb_append, ih, Tele.arrayFvb_append, Nat.max_assoc]

/-- The first part of an ordered list is ordered. -/
theorem localsAfter_left {xs ys : List Expr} {low : Nat} (h : LocalsAfter (xs ++ ys) low) :
    LocalsAfter xs low := by
  induction ys using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton ys y ih =>
    rw [← List.append_assoc] at h
    generalize split : (xs ++ ys) ++ [y] = zs at h
    cases h with
    | locals_after_nil => simp at split
    | locals_after_snoc p a _ depth ordered lower prev =>
      obtain ⟨rfl, _⟩ := List.append_inj' split rfl
      exact ih prev

/-- Ordered lists are concatenated when the second one lies above every
variable of the first. -/
theorem localsAfter_append {xs ys : List Expr} (first : LocalsAfter xs 0)
    (second : LocalsAfter ys (arrayFvb xs)) : LocalsAfter (xs ++ ys) 0 := by
  generalize bound : arrayFvb xs = low at second
  induction second with
  | locals_after_nil => simpa using first
  | locals_after_snoc p a low depth ordered lower _ ih =>
    rw [← List.append_assoc]
    refine .locals_after_snoc _ _ _ _ ?_ (Nat.zero_le _) (ih bound)
    rw [arrayFvb_concat, bound]
    exact Nat.max_le.mpr ⟨lower, ordered⟩

end VLean.K.Family.Member
