import Proof.K.Nested.ArrayOps.Inventory
import Proof.K.Nested.Shift.Leaves

set_option autoImplicit false
namespace VLean.K.Nested.ArrayOps
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open Judgment.Stuck (array_nil array_snoc checkConcat readsConcat)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

/-- Every matching unit request reads the reversal of its decoded source array. -/
theorem reverseReads (store : Store key params pvs heights traces events d)
    (checked : checkReverse key = true) (concat : checkConcat key = true) :
    Shift.ReverseReads events (Arrays.readArray d traces) := by
  intro xs vs sent
  induction length : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
      generalizing xs vs with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 108 ≠ 2) sent
    simp only [reverseMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [reverseNil, reverseSnoc, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl⟩ := payload
    · have nil := array_nil h store (start := 16) (by decide) (h.poly (e := c 17) (by decide))
      rw [nil, List.reverse_nil]
    · have src := array_snoc h store (start := 60) (prior := 37) (entry := 51)
        (by decide) (h.column (rhs := k 1) (by decide))
        (h.column (rhs := c 37) (by decide)) (h.column (rhs := c 51) (by decide))
      have empty := array_nil h store (start := 23) (by decide) (h.poly (e := c 24) (by decide))
      have single := array_snoc h store (start := 16) (prior := 23) (entry := 51)
        (by decide) (h.column (rhs := k 1) (by decide))
        (h.column (rhs := c 23) (by decide)) (h.column (rhs := c 51) (by decide))
      have out := readsConcat store concat
        (h.request (message := [c 16, c 44, c 30]) (by decide))
      have smaller : (Arrays.readArray d traces (cell r.cur 37)).length <
          (Arrays.readArray d traces (cell r.cur 60)).length := by simp [src]
      have prev := ih _ (length ▸ smaller)
        (h.request (message := [c 37, c 44]) (by decide)) rfl
      simp only [total, single, empty, List.nil_append] at out
      simp only [total] at prev
      rw [src, out, prev, List.reverse_append, List.reverse_singleton]

end VLean.K.Nested.ArrayOps
