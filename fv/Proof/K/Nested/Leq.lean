import Proof.K.Nested.Leq.Ordinary
import Proof.K.Nested.Leq.IMax

/-! The ClLeq unit lookup semantics for the level decoder of the checked K
batch. The same result supplies all consumers of `Substitution.ReadsClLeq`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Leq
open Swirl LevelMax Expressions Substitution

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem clLeq_of_request (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (neq : Nested.Levels.checkClNeq key = true)
    (subst1 : checkSubst1 key = true) (byCases : checkByCases key = true)
    (inventory : checkClLeq key = true) (simpReads : ReadsClSimp traces events) :
    ReadsClLeq traces events := by
  intro f
  induction rank : f.val using Nat.strong_induction_on generalizing f with
  | ind _ ih =>
    intro l r d res sent
    obtain ⟨m, among, row, live, message⟩ :=
      receive batch (by decide : 212 ≠ 2) inventory sent
    have earlier {g : F} (lt : g.val < f.val) : ReadsClLeqAt traces events g :=
      ih _ (rank ▸ lt) rfl
    change m ∈ [fuelZero] ++ ordinaryMembers ++ imaxMembers at among
    rcases List.mem_append.mp among with ordinary | imax
    · rcases List.mem_append.mp ordinary with zero | positive
      · obtain rfl := List.mem_singleton.mp zero
        change [f, l, r, d, res] = [(0 : F), cell row.cur 121, cell row.cur 128, cell row.cur 118, 0] at message
        simp only [List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
        rw [show (0 : F).val = 0 by decide, ConLeche.Level.leqCore]
        rfl
      · exact ordinary_of_row batch levelStore live positive message earlier
    · exact imax_of_row batch levelStore neq subst1 byCases simpReads live imax message earlier

/-- Derive the comparison hypothesis from the existing simplification and level providers. -/
theorem readsClLeq (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (neq : Nested.Levels.checkClNeq key = true)
    (subst1 : checkSubst1 key = true) (byCases : checkByCases key = true)
    (comb : checkComb key = true) (simpInventory : checkSimp key = true)
    (inventory : checkClLeq key = true) : ReadsClLeq traces events :=
  clLeq_of_request batch levelStore neq subst1 byCases inventory
    (clSimp_of_request batch levelStore comb simpInventory)

end VLean.K.Nested.Leq
