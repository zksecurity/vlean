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

/-- Every matching unit request reads the total prefix of its decoded source array. -/
theorem takeReads (store : Store key params pvs heights traces events d)
    (checked : checkTake key = true) (concat : checkConcat key = true) :
    Shift.TakeReads events (Arrays.readArray d traces) := by
  intro xs n p sent
  induction length : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
      generalizing xs n p with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 197 ≠ 2) sent
    simp only [takeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      simp only [takeZero, takeNil, takeCons, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · have nil := array_nil h store (start := 22) (by decide) (h.poly (e := c 23) (by decide))
      simpa only [show (0 : F).val = 0 from rfl, List.take_zero] using nil
    · have src := array_nil h store (start := 110) (by decide) (h.poly (e := c 111) (by decide))
      have out := array_nil h store (start := 103) (by decide) (h.poly (e := c 104) (by decide))
      rw [out, src, List.take_nil]
    · have empty := array_nil h store (start := 112) (by decide) (h.poly (e := c 113) (by decide))
      have single := array_snoc h store (start := 133) (prior := 112) (entry := 100)
        (by decide) (h.column (rhs := k 1) (by decide))
        (h.column (rhs := c 112) (by decide)) (h.column (rhs := c 100) (by decide))
      have joined : Judgment.Stuck.ReadsConcat d traces events := readsConcat store concat
      have src := joined (h.request (message := [c 133, c 140, c 147]) (by decide))
      have out := joined (h.request (message := [c 133, c 126, c 119]) (by decide))
      simp only [total, single, empty, List.nil_append, List.singleton_append] at src out
      have smaller : (Arrays.readArray d traces (cell r.cur 140)).length <
          (Arrays.readArray d traces (cell r.cur 147)).length := by simp [src]
      have prev := ih _ (length ▸ smaller)
        (h.request (message := [c 140, c 109, c 126]) (by decide)) rfl
      have count := valAddOne (h.natBound (col := 109) (by decide))
      simp only [total] at prev
      rw [src, out, count, List.take_succ_cons, prev]

end VLean.K.Nested.ArrayOps
