import Proof.K.AxiomSets.Prior.Staged.Terms
import Proof.K.Family.Recursive.Fold

/-! The references of the recursive calls of one constructor, from the
requests on bus 69. The rows build each call from the hypothesis at the same
position and from the recursor of the target member, applied to the prefix.
So the calls mention only the prefix, the recursors of the block and the
hypotheses. No judgment of the rows is interpreted. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Prior.Staged
open Swirl Core Core.Families Expressions
open TermAdmission (References)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open Judgment.Stuck (array_nil array_snoc)
open Family.Recursive

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {b : Block} {P : Nat → Prop}

/-- The calls are bounded by the hypotheses. -/
private def Bounded (P : Nat → Prop) (d : Decoders) (traces : List (Option Trace)) (hyps calls : F) :
    Prop :=
  (∀ h ∈ Arrays.readArray d traces hyps, References P h) →
    ∀ x ∈ Arrays.readArray d traces calls, References P x

private theorem recursive_step (store : Store key params pvs heights traces events d)
    (helpers : Helpers d traces events) (live : Active params events hypsRecursive r)
    (targets : ReadsTarget d traces events b (cell r.cur 27) (cell r.cur 240) (cell r.cur 170)
      (cell r.cur 270) (cell r.cur 177) (cell r.cur 153))
    (pre : ∀ x ∈ Arrays.readArray d traces (cell r.cur 177), References P x)
    (recursors : ∀ m ∈ b.members, P m.recursor.index)
    (prior : Bounded P d traces (cell r.cur 205) (cell r.cur 184)) :
    Bounded P d traces (cell r.cur 116) (cell r.cur 43) := by
  have hyps := array_snoc live store (start := 116) (prior := 205) (entry := 89) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 205) (by decide))
    (live.column (rhs := c 89) (by decide))
  have calls := array_snoc live store (start := 43) (prior := 184) (entry := 247) (by decide)
    (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 184) (by decide))
    (live.column (rhs := c 247) (by decide))
  obtain ⟨member, memberAt, _, _, applied, _⟩ := targets
    (live.request (bus := 74)
      (message := [c 27, c 240, c 170, c 270, c 177, c 153, c 283, c 123, c 135, c 222, c 160])
      (by decide))
  have argument := helpers.apps (live.request (bus := 61) (message := [c 295, c 4, c 11]) (by decide))
  have motiveIndices := helpers.apps
    (live.request (bus := 61) (message := [c 135, c 263, c 144]) (by decide))
  have recursorIndices := helpers.apps
    (live.request (bus := 61) (message := [c 222, c 263, c 231]) (by decide))
  have hyp := helpers.closePi (live.request (bus := 62) (message := [c 98, c 4, c 107]) (by decide))
  have call := helpers.closeLam (live.request (bus := 63) (message := [c 34, c 4, c 247]) (by decide))
  have hypBody := app_read store (live.expr (start := 98) (by decide))
    (live.column (col := 99) (rhs := k 4) (by decide))
  rw [live.column (col := 100) (rhs := c 144) (by decide),
    live.column (col := 101) (rhs := c 11) (by decide)] at hypBody
  have callBody := app_read store (live.expr (start := 34) (by decide))
    (live.column (col := 35) (rhs := k 4) (by decide))
  rw [live.column (col := 36) (rhs := c 231) (by decide),
    live.column (col := 37) (rhs := c 11) (by decide)] at callBody
  have hypLocal := fvar_read store (live.expr (start := 89) (by decide))
    (live.column (col := 90) (rhs := k 1) (by decide))
  rw [live.column (col := 92) (rhs := c 107) (by decide)] at hypLocal
  simp only [total] at memberAt applied argument motiveIndices recursorIndices
  simp only [total] at hyp call hypBody callBody hypLocal
  rw [hypBody, motiveIndices, argument] at hyp
  rw [callBody, recursorIndices, argument] at call
  have head : References P (readExpr d traces (cell r.cur 222)) := by
    rw [applied]
    exact references_apps.mpr ⟨recursors member (List.mem_of_getElem? memberAt), pre⟩
  intro all x mem
  rw [hyps] at all
  rw [calls] at mem
  rcases List.mem_append.mp mem with old | new
  · exact prior (fun h inside => all h (List.mem_append_left _ inside)) x old
  · obtain rfl := List.mem_singleton.mp new
    have last := all _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [hypLocal] at last
    exact references_call hyp call last head

/-- The calls of a request on bus 69 mention only the references of the prefix,
the recursors of the block and the references of the hypotheses. -/
theorem references_calls (store : Store key params pvs heights traces events d)
    (helpers : Helpers d traces events) (checked : Family.Recursive.checkInventory key = true)
    {block recs ps levels pre motives least fields domains hyps calls recursive flag rank : F}
    (targets : ReadsTarget d traces events b block recs ps levels pre motives)
    (binders : ∀ x ∈ Arrays.readArray d traces pre, References P x)
    (recursors : ∀ m ∈ b.members, P m.recursor.index)
    (sent : ((69, [block, recs, ps, levels, pre, motives, least, fields, domains, hyps, calls,
      recursive, flag, rank]), (1 : F)) ∈ events)
    (all : ∀ h ∈ Arrays.readArray d traces hyps, References P h) :
    ∀ x ∈ Arrays.readArray d traces calls, References P x := by
  suffices Bounded P d traces hyps calls from this all
  clear all
  induction height : rank.val using Nat.strong_induction_on
    generalizing fields domains hyps calls recursive flag rank with
  | ind _ ih =>
    subst height
    obtain ⟨m, among, r, live, payload⟩ := provider_of_request store.batch
      (checkInventory_bus checked (bus := 69) (members := hypsMembers) (by simp [rules]))
      (by decide) sent
    simp only [hypsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    all_goals
      simp only [hypsNil, hypsPlain, hypsRecursive, hypsErased, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
    · intro _ x mem
      rw [array_nil live store (start := 11) (by decide) (live.poly (e := c 12) (by decide))] at mem
      exact (List.not_mem_nil mem).elim
    · have before := live.request (bus := 69) (message := [c 4, c 96, c 65, c 110, c 72, c 51, c 48,
        c 86, c 79, c 41, c 11, c 103, c 93, c 139]) (by decide)
      have lt := live.child_lt (parent := 132) (child := 139) (lo := 140) (hi := 141) (by decide)
        (by decide) (fold_rank store.batch checked before)
      exact ih _ lt before rfl
    · have before := live.request (bus := 69) (message := [c 27, c 240, c 170, c 270, c 177, c 153,
        c 132, c 198, c 191, c 205, c 184, c 212, c 219, c 322]) (by decide)
      have lt := live.child_lt (parent := 304) (child := 322) (lo := 323) (hi := 324) (by decide)
        (by decide) (fold_rank store.batch checked before)
      exact recursive_step store helpers live targets binders recursors (ih _ lt before rfl)
    · have before := live.request (bus := 69) (message := [c 18, c 119, c 88, c 133, c 95, c 74,
        c 71, c 109, c 102, c 64, c 25, c 126, c 116, c 182]) (by decide)
      have lt := live.child_lt (parent := 164) (child := 182) (lo := 183) (hi := 184) (by decide)
        (by decide) (fold_rank store.batch checked before)
      exact ih _ lt before rfl

end VLean.K.AxiomSets.Prior.Staged
