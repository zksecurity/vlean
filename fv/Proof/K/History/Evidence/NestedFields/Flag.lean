import Proof.K.Nested.Gates.Requests
import Proof.K.Nested.SealMembers.Inventory
import Proof.K.Expressions.Arithmetic

/-! The recursion flag of a nested block is a bit.

The header row does not constrain its column 186. The certificate of the block
requests this column on bus 406. The four rows on that bus scan the
constructors of the block: a scan ends with 0 or 1, and each other row copies
the value of a later position. -/

set_option autoImplicit false
namespace VLean.K.History.NestedFields
open Swirl Expressions
open Judgment.Normal (provider_of_request)
open Nested

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- Every requested value of the scan is 0 or 1. -/
theorem scan_bit (batch : Batch key params pvs heights traces events)
    (checked : SealMembers.checkInventory key = true) {b f t j acc : F}
    (sent : ((406, [b, f, t, j, acc]), (1 : F)) ∈ events) : acc = 0 ∨ acc = 1 := by
  induction outer : 2 ^ 28 - t.val using Nat.strong_induction_on generalizing t j with
  | ind _ later =>
  induction inner : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request batch (SealMembers.checkedBus checked (bus := 406) (rows := SealMembers.flagMembers)
      (by simp [SealMembers.buses])) (by decide) sent
  simp only [SealMembers.flagMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _] = _ at message
    simp only [total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
    subst outer inner
  · exact .inl rfl
  · exact .inr rfl
  · have next := valAddOne (live.natBound (col := 111) (by decide))
    have bound := live.natBound (col := 111) (by decide)
    exact ih _ (by simp only [total]; rw [next]; omega)
      (live.request (bus := 406) (message := [c 59, c 108, c 117, k 1 +ₑ c 111, c 56]) (by decide)) rfl
  · have next := valAddOne (live.natBound (col := 99) (by decide))
    have bound := live.natBound (col := 99) (by decide)
    exact later _ (by simp only [total]; rw [next]; omega)
      (live.request (bus := 406) (message := [c 59, c 66, k 1 +ₑ c 99, k 0, c 56]) (by decide)) rfl

/-- The flag column of a header row with a certificate is 0 or 1. -/
theorem flag_bit (batch : Batch key params pvs heights traces events)
    (gates : Gates.checkInventory key = true) (scan : SealMembers.checkInventory key = true)
    (header : Header.checkInventory key = true) {j : Nat} {r : Frame}
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (sent : Gates.Sent events 408 [cell r.cur 56, cell r.cur 80]) :
    cell r.cur 186 = 0 ∨ cell r.cur 186 = 1 :=
  scan_bit batch scan (Gates.released_of_certified batch gates header row sent).flag

end VLean.K.History.NestedFields
