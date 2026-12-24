import Proof.K.Judgment.Normal.Routing

/-! The ranks in the eight Stuck provider messages of AIR 234. This
inventory is independent of the interpretation of their premises. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Normal
open Swirl
open LevelNorm (Member natural)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def stuckProvider (selector subject : Nat) (neutral : F) (rank : Nat) : Member where
  air := 234
  selector := selector
  mult := 347 + selector
  bus := 148
  message := [c subject, k neutral, c rank]
  zeros := []
  reads := []
  splits := [natural selector rank]

private def stuckProviders : List Member :=
  [stuckProvider 2 30 1 39, stuckProvider 3 60 1 69, stuckProvider 4 66 1 84,
   stuckProvider 5 189 1 198, stuckProvider 6 244 1 253, stuckProvider 7 141 1 150,
   stuckProvider 8 102 1 111, stuckProvider 9 68 0 77]

def checkStuckRanks (key : OracleCircuit) : Bool := checkBus key 148 stuckProviders

#guard Generated.candidateCircuit.any checkStuckRanks

theorem stuckRankBound {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {i neutral rank : F} (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkStuckRanks key = true)
    (sent : ((148, [i, neutral, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := provider_of_request batch checked (by decide) sent
  simp only [stuckProviders, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [stuckProvider, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload <;>
    obtain ⟨_, _, rfl⟩ := payload <;>
    exact h.natBound (by decide)

end VLean.K.Judgment.Normal
