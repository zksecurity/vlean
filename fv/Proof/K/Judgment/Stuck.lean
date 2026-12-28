import Proof.K.Judgment.Stuck.BaseRows
import Proof.K.Judgment.Stuck.RecursorRows

/-! Interpretation of unit Stuck requests supplied by AIR 234. Red and
Infer premises use the judgment induction at strictly smaller ranks.
The recursive Stuck premises use the separate Stuck induction arm. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Stuck
open Swirl Core Core.Families Expressions
open Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- All eight bus 148 providers are interpreted with the existing Core
constructors. Declaration hypotheses apply only to unit store reads, and
ranked records are used only below the rank of the request. -/
theorem step (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (ranges : Normal.checkStuckRanks key = true)
    (spineLayout : Spine.checkInventory key = true) (concatLayout : checkConcat key = true)
    (judgments : JudgmentRouting.checkInventory key = true) (ranks : Ranks.checkProviderInventory key = true)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (arrayReader : d.readLevels = Arrays.readLevels traces)
    {i rank : F} {neutral : Bool} (reads : RankedDeclarations Γ d events rank.val)
    (sent : ((148, [i, if neutral then 1 else 0, rank]), (1 : F)) ∈ events)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events rank.val) :
    Recursive.Stuck (Recursive.Full Γ.1 Γ.2) (readExpr d traces i) neutral := by
  have spines : Spine.ReadsSpine d traces events := Spine.readsSpine store spineLayout
  have concat : ReadsConcat d traces events := readsConcat store concatLayout
  have routing := Routing.of_batch store.batch judgments ranks
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request store.batch inventory (by decide) sent
  simp only [members, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [fvar, const, proj, recMany, recOne, recOpaque, quot, succ, provider,
      List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at payload <;>
    obtain ⟨rfl, flag, rfl⟩ := payload <;>
    cases neutral <;>  (try exact ((by decide : (1 : F) ≠ 0) flag).elim) <;>
    try (change (0 : F) = 1 at flag; exact ((by decide : (0 : F) ≠ 1) flag).elim)
  · exact fvar_row h store spines
  · exact const_row h store spines reads
  · exact proj_row h store spines routing ranges earlier stuckEarlier
  · exact recMany_row h store spines concat reads routing ranges earlier stuckEarlier
  · exact recOne_row h store spines concat reads routing ranges level reader earlier stuckEarlier
  · exact recOpaque_row h store spines concat reads routing ranges earlier stuckEarlier
  · exact quot_row h store spines concat reads routing ranges earlier stuckEarlier
  · exact succ_row h store arrayReader reads routing ranges earlier stuckEarlier

end VLean.K.Judgment.Stuck
