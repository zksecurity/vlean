import Proof.K.Nested.SealMembers.Flag

/-! NpMemOkAll and NpCtorOkAll, the loops over the members and over all
constructors. A closed loop holds the unit request of each entry. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl Expressions Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (provider_of_request)
open Typing (Request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}

/-- `NpMemOkAll(n)`: the first `n` members are checked. -/
theorem npMemOkAll_of_request (set : Setting key params pvs heights traces events d b first p w)
    {n : F} (sent : Request events 414 [b, first, n]) :
    ∀ s : F, s.val < n.val → Request events 403 [b, first, s] := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request set.store.batch (checkedBus set.checked (bus := 414) (rows := membersMembers)
        (by simp [buses])) (by decide) sent
    simp only [membersMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      subst size
      intro s lt
    · exact (Nat.not_lt_zero _ lt).elim
    · have next := valAddOne (live.natBound (col := 66) (by decide))
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
      · exact ih _ (by rw [next]; exact Nat.lt_succ_self _)
          (live.request (bus := 414) (message := [c 56, c 63, c 66]) (by decide)) rfl s below
      · rw [Fin.ext same]
        exact live.request (bus := 403) (message := [c 56, c 63, c 66]) (by decide)

/-- `NpCtorOkAll(t, j)`: every constructor of the members below `t` is checked,
and so are the first `j` constructors of `t`. -/
def CtorLoop (events : List Event) (b first : F) (p : PublicBlock) (t j : F) : Prop :=
  (∀ s : F, s.val < t.val → ∃ m, p.original.members[s.val]? = some m ∧ m.ctors.length < 2013265921 ∧
    ∀ l : F, l.val < m.ctors.length → Request events 405 [b, first, s, l]) ∧
  ∀ l : F, l.val < j.val → Request events 405 [b, first, t, l]

theorem npCtorOkAll_of_request (set : Setting key params pvs heights traces events d b first p w)
    {t j : F} (sent : Request events 415 [b, first, t, j]) : CtorLoop events b first p t j := by
  induction outer : t.val using Nat.strong_induction_on generalizing t j with
  | ind _ earlier =>
    induction inner : j.val using Nat.strong_induction_on generalizing j with
    | ind _ ih =>
      obtain ⟨m, among, row, live, message⟩ :=
        provider_of_request set.store.batch (checkedBus set.checked (bus := 415) (rows := ctorsMembers)
          (by simp [buses])) (by decide) sent
      simp only [ctorsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl
      all_goals
        change [_, _, _, _] = _ at message
        simp only [total, List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl⟩ := message
        subst outer inner
      · exact ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
      · have next := valAddOne (live.natBound (col := 37) (by decide))
        have before := ih _ (by rw [next]; exact Nat.lt_succ_self _)
          (live.request (bus := 415) (message := [c 27, c 34, c 40, c 37]) (by decide)) rfl
        refine ⟨before.1, fun l lt => ?_⟩
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
        · exact before.2 l below
        · rw [Fin.ext same]
          exact live.request (bus := 405) (message := [c 27, c 34, c 40, c 37]) (by decide)
      · have next := valAddOne (live.natBound (col := 96) (by decide))
        have before := earlier _ (by rw [next]; exact Nat.lt_succ_self _)
          (live.request (bus := 415) (message := [c 56, c 63, c 96, c 66]) (by decide)) rfl
        obtain ⟨m, hit, _, _, count, _⟩ := set.block.members (live.request (bus := 226)
          (message := [c 56, c 63, c 96, c 72, c 69, c 66, c 99, c 108]) (by decide))
        refine ⟨fun s lt => ?_, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
        · exact before.1 s below
        · rw [Fin.ext same]
          refine ⟨m, hit, by rw [count]; exact Fin.isLt _, fun l lt => before.2 l ?_⟩
          rw [count] at lt
          exact lt

end VLean.K.Nested.SealMembers
