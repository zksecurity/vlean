import Proof.K.Judgment.NatProduct.Inner

/-! A unit NatProductPrefix request gives the Core derivation of the
product of the limbs of the first factor from its index on, by induction
on the distance of the index from `2 ^ 28`. The earlier request of
`nat-product-step` has the same factors and the next index, which stays
below the limb count of the first factor. Both providers read the NAT
records of the two factors and of the result, so the request states that
the three identifiers are literals. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatProduct
open Swirl Core Expressions
open Core.Arithmetic Core.Primitive
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

/-- The length of the NatProductInner request of `nat-product-step` is the
largest of the limb count of `u` plus one, the limb count of `b` and the
limb count of `v`. -/
private theorem stepEnd_val (h : Active params events prefixStep r)
    (nu : (cell r.cur 44).val < 2 ^ 28) (nb : (cell r.cur 29).val < 2 ^ 28)
    (nv : (cell r.cur 53).val < 2 ^ 28) :
    (total params r stepEnd).val =
      max (max ((cell r.cur 44).val + 1) (cell r.cur 29).val) (cell r.cur 53).val := by
  have shifted := valAddOne nu
  have first : (1 + cell r.cur 44 + cell r.cur 68).val =
      max ((1 : F) + cell r.cur 44).val (cell r.cur 29).val :=
    stepMaximum h (g := stepFirst) (by decide) (by decide) (by omega) nb
      (by simp only [stepFirst, total]; grind) (by simp only [stepFirst, total]; grind)
  have last : (1 + cell r.cur 44 + cell r.cur 68 + cell r.cur 75).val =
      max ((1 : F) + cell r.cur 44 + cell r.cur 68).val (cell r.cur 53).val :=
    stepMaximum h (g := stepLast) (by decide) (by decide) (by rw [first, shifted]; omega) nv
      (by simp only [stepLast, total]; grind) (by simp only [stepLast, total]; grind)
  change (1 + cell r.cur 44 + cell r.cur 68 + cell r.cur 75).val = _
  rw [last, first, shifted]

/-- A NatProductPrefix request: its two factors and its result are
literals in the relation of the product from the index on. -/
theorem prefix_of_request (store : Store key params pvs heights traces events d)
    (prefixes : checkPrefix key = true) (inner : checkInner key = true)
    (literals : Literals.checkInventory key = true) (digits : RecordedDigit d traces events)
    {a b i v : F} (sent : ((103, [a, b, i, v]), (1 : F)) ∈ events) :
    ∃ x y z : Literal, readExpr d traces a = x.expr ∧ readExpr d traces b = y.expr ∧
      readExpr d traces v = z.expr ∧ NatProductPrefix x.digits y.digits i.val z.digits := by
  suffices ∀ n : Nat, ∀ {i v : F}, 2 ^ 28 - i.val = n →
      ((103, [a, b, i, v]), (1 : F)) ∈ events →
      ∃ x y z : Literal, readExpr d traces a = x.expr ∧ readExpr d traces b = y.expr ∧
        readExpr d traces v = z.expr ∧ NatProductPrefix x.digits y.digits i.val z.digits from
    this _ rfl sent
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i v distance sent
    obtain ⟨m, listed, r, h, message⟩ :=
      Normal.provider_of_request store.batch prefixes (by decide) sent
    simp only [prefixMembers, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · simp only [prefixStart, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      obtain ⟨x, lx⟩ := read h store literals digits (start := 18) (by decide) (by decide)
      obtain ⟨y, ly⟩ := read h store literals digits (start := 27) (by decide) (by decide)
      obtain ⟨z, lz⟩ := read h store literals digits (start := 39) (by decide) (by decide)
      have atEnd : cell r.cur 36 = cell r.cur 20 := h.column (rhs := c 20) (by decide)
      have empty : cell r.cur 41 = 0 := h.poly (e := c 41) (by decide)
      exact ⟨x, y, z, lx.expr, ly.expr, lz.expr,
        .nat_product_start _ _ (by rw [atEnd]; exact lx.length.symm)
          (lz.length.trans (congrArg Fin.val empty))⟩
    · simp only [prefixStep, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      obtain ⟨x, lx⟩ := read h store literals digits (start := 18) (by decide) (by decide)
      obtain ⟨y, ly⟩ := read h store literals digits (start := 27) (by decide) (by decide)
      obtain ⟨w, lw⟩ := read h store literals digits (start := 42) (by decide) (by decide)
      obtain ⟨z, lz⟩ := read h store literals digits (start := 51) (by decide) (by decide)
      have index : (cell r.cur 39).val < 2 ^ 28 := h.natBound (by decide)
      have present : (cell r.cur 39).val < (cell r.cur 20).val :=
        (Range.lt28 index lx.bound
          (h.bound (s := ⟨c 1, k (-1) +ₑ c 20 +ₑ c 39 *ₑ k (-1), 60, 61⟩) (by decide) h.live)
          (by simp only [total]; grind)).1
      have succ := valAddOne index
      have limb := lx.limb (h.request (bus := 95) (message := [c 18, c 39, c 36]) (by decide))
      have prior := h.request (bus := 103) (message := [c 18, c 27, k 1 +ₑ c 39, c 42])
        (by decide)
      simp only [List.map_cons, List.map_nil, total] at prior
      obtain ⟨x', y', w', ex, ey, ew, earlier⟩ :=
        ih (2 ^ 28 - ((1 : F) + cell r.cur 39).val) (by omega) rfl prior
      obtain rfl := lx.unique ex
      obtain rfl := ly.unique ey
      obtain rfl := lw.unique ew
      have loop := h.request (bus := 104) (message := [c 27, c 42, c 51, c 36, stepEnd, k 0])
        (by decide)
      simp only [List.map_cons, List.map_nil] at loop
      obtain ⟨y', w', z', ey', ew', ez, steps⟩ := inner_of_request store inner literals digits loop
      obtain rfl := ly.unique ey'
      obtain rfl := lw.unique ew'
      obtain rfl := lz.unique ez
      rw [stepEnd_val h lw.bound ly.bound lz.bound, ← lw.length, ← ly.length, ← lz.length,
        ← limb] at steps
      rw [succ] at earlier
      exact ⟨x, y, z, lx.expr, ly.expr, lz.expr,
        .nat_product_step _ _ _ (lx.length ▸ present) earlier steps⟩

end VLean.K.Judgment.NatProduct
