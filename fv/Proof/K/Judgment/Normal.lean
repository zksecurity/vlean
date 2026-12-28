import Proof.K.Judgment.Normal.Rows
import Proof.K.Judgment.Normal.StuckRank

/-! Interpretation of actual unit requests on Normal bus 155. Projection
recurses through a strictly smaller Normal message. The Stuck provider
is also used at a strictly smaller rank, so its interpretation can be
supplied by the Stuck arm of simultaneous judgment induction. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Normal
open Swirl Core Core.Families Expressions
open Application (Store)
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

theorem rank_bound (batch : Batch key params pvs heights traces events)
    (inventory : checkInventory key = true)
    {i stage rank : F} (sent : ((155, [i, stage, rank]), (1 : F)) ∈ events) :
    rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ := provider_of_request batch inventory (by decide) sent
  simp only [members, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp only [shape, stuck, partialRec, partialQuot, proj, List.map_cons, List.map_nil,
      total, List.cons.injEq, and_true] at payload <;>
    obtain ⟨_, _, rfl⟩ := payload <;> exact h.natBound (by decide)

private theorem stuck_row {r : Frame} (h : Active params events stuck r)
    (batch : Batch key params pvs heights traces events)
    (ranges : checkStuckRanks key = true)
    (earlier : StuckBelow (d.reading traces) Γ events (cell r.cur 20).val) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces (cell r.cur 5)) (cell r.cur 14).val := by
  have sent : ((148, [cell r.cur 5, cell r.cur 17, cell r.cur 25]), (1 : F)) ∈ events :=
    h.request (message := [c 5, c 17, c 25]) (by decide)
  have lt := h.child_lt (parent := 20) (child := 25) (lo := 26) (hi := 27)
    (by decide) (by decide) (stuckRankBound batch ranges sent)
  have poly := h.poly (e := .mul (c 17) (.add (.lit (-1)) (c 17))) (by decide)
  simp only [total] at poly
  have mode := h.mode (stage := 14) (by decide)
  rcases (babyBear_mul_eq_zero _ _).mp poly with off | on
  · rw [off] at sent
    exact Equality.base (Γ := Γ) (.normal_stuck _ _ false mode (earlier (neutral := false) lt sent))
  · have bit : cell r.cur 17 = 1 := by grind
    rw [bit] at sent
    exact Equality.base (Γ := Γ) (.normal_stuck _ _ true mode (earlier (neutral := true) lt sent))

/-- The Normal step takes only lower-rank recursive judgments and
recursor data. The shape and spine premises use unranked store observations. -/
theorem step (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (ranges : checkStuckRanks key = true)
    (spines : Spine.ReadsSpine d traces events)
    (shapes : Equality.ShapeGuards (d.reading traces) Γ events)
    (slots : ReadsSlots Γ.1 d events) (pub : ReadsPublic Γ.1 d events)
    {i stage rank : F} (data : RankedRecData Γ.1 d events rank.val)
    (sent : ((155, [i, stage, rank]), (1 : F)) ∈ events)
    (normEarlier : Below (d.reading traces) Γ events rank.val)
    (stuckEarlier : StuckBelow (d.reading traces) Γ events rank.val) :
    Recursive.Normal (Recursive.Full Γ.1 Γ.2) (readExpr d traces i) stage.val := by
  obtain ⟨m, hm, r, h, payload⟩ := provider_of_request store.batch inventory (by decide) sent
  simp only [members, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp only [shape, stuck, partialRec, partialQuot, proj, List.map_cons, List.map_nil,
      total, List.cons.injEq, and_true] at payload <;>
    obtain ⟨rfl, rfl, rfl⟩ := payload
  · exact Equality.base (Γ := Γ) (.normal_shape _ _ (h.mode (stage := 14) (by decide))
      (shapes (h.request (message := [c 5]) (by decide))))
  · exact stuck_row h store.batch ranges stuckEarlier
  · exact partial_rec_row h store spines slots pub data
  · exact partial_quot_row h store spines slots
  · exact proj_row h store spines slots normEarlier (fun req => rank_bound store.batch inventory req)

/-- Assemble the unchanged `Conversion.ReadsNormal` interface from an
evaluated batch. Only projection invokes the Normal induction hypothesis.
Every provider rank is below `2 ^ 28`, so that cut covers all recursor data
read by the rows. -/
theorem readsNormal (store : Store key params pvs heights traces events d)
    (inventory : checkInventory key = true) (ranges : checkStuckRanks key = true)
    (spines : Spine.checkInventory key = true)
    (shapes : Equality.ShapeGuards (d.reading traces) Γ events)
    (slots : ReadsSlots Γ.1 d events) (pub : ReadsPublic Γ.1 d events)
    (data : RankedRecData Γ.1 d events (2 ^ 28))
    (stuckEarlier : StuckBelow (d.reading traces) Γ events (2 ^ 28)) :
    Conversion.ReadsNormal (d.reading traces) Γ events := by
  have spineReads : Spine.ReadsSpine d traces events := Spine.readsSpine store spines
  intro i stage rank sent
  induction n : rank.val using Nat.strong_induction_on generalizing i stage rank with
  | ind _ ih =>
    refine step store inventory ranges spineReads shapes slots pub
      (data.mono (rank_bound store.batch inventory sent).le) sent ?_
      (fun lt req => stuckEarlier (lt.trans (rank_bound store.batch inventory sent)) req)
    intro child mode k lt req
    exact ih _ (n ▸ lt) req rfl

end VLean.K.Judgment.Normal
