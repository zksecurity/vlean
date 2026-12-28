import Proof.K.Nested.Tele.Rows

set_option autoImplicit false
namespace VLean.K.Nested.Tele
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open Judgment.Stuck (array_nil checkConcat readsConcat)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem npDropL_of_request (store : Store key params pvs heights traces events d)
    (checked : checkDrop key = true) (concat : checkConcat key = true)
    {xs n ys : F} (sent : ((198, [xs, n, ys]), (1 : F)) ∈ events) :
    Arrays.readArray d traces ys = (Arrays.readArray d traces xs).drop n.val := by
  induction length : (Arrays.readArray d traces xs).length using Nat.strong_induction_on
      generalizing xs n ys with
  | ind _ ih =>
    obtain ⟨m, among, r, h, payload⟩ :=
      provider_of_request store.batch checked (by decide : 198 ≠ 2) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
    · exact List.drop_zero.symm
    · have src := array_nil h store (start := 103) (by decide) (h.poly (e := c 104) (by decide))
      have out := array_nil h store (start := 110) (by decide) (h.poly (e := c 111) (by decide))
      rw [out, src, List.drop_nil]
    · have src := cons_at store (readsConcat store concat) h
        (nil := 112) (single := 119) (head := 100) (tail := 126) (out := 133)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have smaller : (Arrays.readArray d traces (cell r.cur 126)).length <
          (Arrays.readArray d traces (cell r.cur 133)).length := by simp [src]
      have prev := ih _ (length ▸ smaller)
        (h.request (message := [c 126, c 109, c 140]) (by decide)) rfl
      have count := valAddOne (h.natBound (col := 109) (by decide))
      simp only [total] at prev
      rw [src, count, List.drop_succ_cons]
      exact prev

end VLean.K.Nested.Tele
