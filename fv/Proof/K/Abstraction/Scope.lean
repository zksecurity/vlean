import Proof.K.Abstraction.Rows

/-! Bus 33 checks a snoc array of free variables whose levels count upward
from its last entry to its first. The array's checked prefix order is the
induction measure. -/

set_option autoImplicit false
namespace VLean.K.Abstraction
open Swirl Core Expressions
open Judgment.Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem scope_of_request (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) {args first : F}
    (sent : ((33, [args, first]), (1 : F)) ∈ events) :
    AbstractionScope (Arrays.readArray d traces args) first.val := by
  have scopeCheck := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inv).1).1
  induction rank : args.val using Nat.strong_induction_on generalizing args first with
  | ind _ ih =>
    obtain ⟨l, mem, r, h, fields⟩ := receive store.batch (by decide) scopeCheck sent
    have same : l = scope := List.mem_singleton.mp mem
    subst l
    let a := cell r.cur
    change [args, first] = [a 1, a 2] at fields
    simp only [List.cons.injEq, and_true] at fields
    obtain ⟨rfl, rfl⟩ := fields
    have arr : ((5, [a 1, a 5, a 6, a 7, a 8, a 9, a 10]), (1 : F)) ∈ events :=
      h.requestAt (bus := 5) (msg := c 1 :: (List.range' 5 6).map c) (by decide) h.live
    have view := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees arr).2.2.2
    rcases view with ⟨_, empty⟩ | ⟨on, lt, step⟩
    · rw [empty]
      exact .nil _
    · have product := h.zero (c 0 *ₑ c 5 -ₑ c 11) (by decide)
      change a 0 * a 5 - a 11 = 0 at product
      have live : a 0 = 1 := h.live
      have gate : a 11 = 1 := by rw [live, on, Fin.one_mul] at product; grind
      have entry : ((3, [a 7, a 12, a 13, a 14, a 15, a 16, a 17, a 18, a 19]), (1 : F)) ∈ events :=
        h.requestAt (bus := 3) (msg := c 7 :: (List.range' 12 8).map c) (by decide) gate
      obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor entry
      have shape : readExpr d traces (a 7) = .fvar (a 2).val (readExpr d traces (a 14)) := by
        have kind : a 12 = 1 := h.column (rhs := k 1) (by decide) gate
        have level : a 13 = a 2 := h.column (rhs := c 2) (by decide) gate
        simpa [construct, ht, hx, hy, kind, level] using eq
      have child : ((33, [a 6, 1 + a 2]), (1 : F)) ∈ events :=
        h.requestAt (msg := [c 6, k 1 +ₑ c 2]) (by decide) gate
      have bound : (a 2).val < 2 ^ 28 :=
        h.split (gate := c 0) (value := c 2) (lo := 3) (hi := 4) (by decide) h.live
      have prev := ih _ (rank ▸ lt) child rfl
      rw [valAddOne bound] at prev
      rw [step, shape]
      exact .snoc _ _ _ prev

end VLean.K.Abstraction
