import Proof.K.Nested.Normal.Bundle

/-! Unit requests of NpDef and NpNorm: chains of stored-definition
unfoldings ending in a rigid term, and the bounded normalization of a stage
bundle.

A delta row reduces its term to an application of a constant, reads the
definition entry of that constant in the view of the bundle, and continues
from the application of the instantiated body to the same arguments. The
level arguments are as many as the entry's universe names, so NpLInst on
the stored body is con-leche's instantiation of the encoded body. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request const_read)
open CoreSoundness (Names term level)
open LevelNorm (Member on eq need natural)
open Shift (readTerm)
open Occur (kind_of_live splitAt)
open VLean.Core.Families.Nested.PublicCheck

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {nu : Nat} {large : Bool}
  {stage : Nat → Core.Families.Context} {view : Nat → ConLeche.Env} {names : Names}

/-- A unit NpDef request: `n` unfoldings of stored definitions of the
bundle's view, with explicit head reductions, ending in a rigid term of
the bundle's stage. -/
theorem npDef_of_request (store : Store key params pvs heights traces events d)
    (hr : checkHR key = true) (rigid : checkRigid key = true) (checked : checkDef key = true)
    (inst1 : Inst1Reads names d traces events) (spines : Spine.ReadsSpine d traces events)
    (ranges : RangeReads d traces events) (closed : ClosedReads names d traces events)
    (apps : Judgment.Quotient.ReadsApps d traces events) (linst : LInstReads d traces events)
    (lengths : LengthReads d events) (headers : HeaderReads events block first nu large)
    (stages : StageReads d events block first stage)
    (views : ViewReads d traces events block first view) (rep : Represents names nu large)
    {b h n e nf : F} (sent : ((259, [block, first, b, h, n, e, nf]), (1 : F)) ∈ events) :
    DefinitionPath (stage (stageOf b.val)) (formalsAt nu large (psOf b.val))
      (view (stageOf b.val)) n.val (readTerm names d traces e) (readTerm names d traces nf) := by
  induction rank : h.val using Nat.strong_induction_on generalizing h n e nf with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 259 ≠ 2) sent
    simp only [defMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      simp only [defStop, defDelta, member, List.map_cons, List.map_nil, total, List.cons.injEq,
        and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · obtain ⟨code, stageEq, _⟩ := bundle_of_live live (b := 56) (ps := 93) (low := 96)
        (by decide) (by decide) (by decide)
      have steps := npHR_of_request store hr inst1
        (live.request (bus := 255) (message := [c 81, c 66, c 84]) (by decide))
      have final := npRigid_of_request store rigid spines ranges closed headers stages rep
        (live.request (bus := 258)
          (message := [c 59, c 75, c 56 +ₑ c 93 *ₑ k (-1), c 93, c 84]) (by decide))
      simp only [total] at steps final
      rw [stageEq, code] at final
      exact .stop steps final
    · obtain ⟨code, stageEq, top⟩ := bundle_of_live live (b := 66) (ps := 163) (low := 199)
        (by decide) (by decide) (by decide)
      have steps := npHR_of_request store hr inst1
        (live.request (bus := 255) (message := [c 118, c 100, c 133]) (by decide))
      have spine := apps (live.request (bus := 61) (message := [c 121, c 56, c 133]) (by decide))
      have head := const_read store (live.expr (start := 121) (by decide))
        (kind_of_live live (start := 121) (tag := 3) (by decide))
      have slot := live.column (col := 123) (rhs := c 76) (by decide)
      have us := live.column (col := 124) (rhs := c 184) (by decide)
      have length : (d.readLevels (cell r.cur 184)).length = (cell r.cur 188).val :=
        lengths (live.record (bus := 6) (start := 184) (width := 6) (by decide))
      have count := live.column (col := 188) (rhs := c 63) (by decide)
      have request := live.request (bus := 243)
        (message := [c 69, c 109, c 130, c 76, c 63, c 166, c 190]) (by decide)
      have unfolded := linst
        (live.request (bus := 174) (message := [c 190, c 184, c 175]) (by decide))
      have next := apps (live.request (bus := 61) (message := [c 175, c 56, c 145]) (by decide))
      have ranged := live.bound
        (s := splitAt 20 (c 66 +ₑ c 130 *ₑ k (-1) +ₑ c 163 *ₑ k (-1)) 213) (by decide) live.live
      have counted := live.bound (s := splitAt 20 (k (-1) +ₑ c 142) 211) (by decide) live.live
      have lt := live.child_lt (parent := 112) (child := 115) (lo := 209) (hi := 210)
        (by decide) (by decide) (live.natBound (col := 115) (by decide))
      have rest := ih _ (rank ▸ lt)
        (live.request (bus := 259)
          (message := [c 69, c 109, c 66, c 115, k (-1) +ₑ c 142, c 145, c 154]) (by decide)) rfl
      simp only [List.map_cons, List.map_nil, total] at steps spine slot us count request
      simp only [splitAt, total] at unfolded next ranged counted rest
      have visible : (cell r.cur 130).val ≤ stageOf (cell r.cur 66).val :=
        stageEq ▸ le28 (live.natBound (col := 130) (by decide)) ranged
          (right := cell r.cur 66 + cell r.cur 163 * (-1 : F)) (by grind)
      obtain ⟨cv, hint, stored, arity, nodup, bound⟩ :=
        views.defn request _ visible (stageOf_le top)
      have covered : (d.readLevels (cell r.cur 184)).length = cv.levelParams.length := by
        rw [length, count, arity]
      have steps' : (cell r.cur 142).val = (-1 + cell r.cur 142 : F).val + 1 := by
        have sum := val_of_diff (left := 1) (right := cell r.cur 142) (by decide) counted
          (by grind)
        change _ = 1 + _ at sum
        omega
      rw [slot, us] at head
      rw [steps']
      refine .delta steps (indexNames.constant (d.slot (cell r.cur 76)))
        ((d.readLevels (cell r.cur 184)).map (level names))
        ((Arrays.readArray d traces (cell r.cur 56)).map (term names id)) cv _ hint ?_ stored
        (by rw [List.length_map, covered]) ?_
      · rw [readTerm, spine, term_apps, head]
        simp only [term, rep.constant]
      · rw [instantiate_encode rep.constant nodup covered _ (arity ▸ bound), ← unfolded,
          ← term_apps, ← next]
        exact rest

/-- A unit NpNorm request: the bounded normalization of the bundle, by a
head normal form or by at most 4096 unfoldings to a rigid term. -/
theorem npNorm_of_request (store : Store key params pvs heights traces events d)
    (hr : checkHR key = true) (inert : checkInert key = true) (hnf : checkHN key = true)
    (rigid : checkRigid key = true) (path : checkDef key = true) (checked : checkNorm key = true)
    (inst1 : Inst1Reads names d traces events) (spines : Spine.ReadsSpine d traces events)
    (ranges : RangeReads d traces events) (closed : ClosedReads names d traces events)
    (apps : Judgment.Quotient.ReadsApps d traces events) (linst : LInstReads d traces events)
    (lengths : LengthReads d events) (headers : HeaderReads events block first nu large)
    (stages : StageReads d events block first stage)
    (views : ViewReads d traces events block first view) (rep : Represents names nu large)
    {b h e nf : F} (sent : ((260, [block, first, b, h, e, nf]), (1 : F)) ∈ events) :
    NormalAt (stage (stageOf b.val)) (formalsAt nu large (psOf b.val)) (view (stageOf b.val))
      (readTerm names d traces e) (readTerm names d traces nf) := by
  obtain ⟨m, among, r, live, message⟩ :=
    provider_of_request store.batch checked (by decide : 260 ≠ 2) sent
  simp only [normMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    simp only [normHn, normDef, member, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  · obtain ⟨code, stageEq, _⟩ := bundle_of_live live (b := 56) (ps := 93) (low := 96)
      (by decide) (by decide) (by decide)
    have normal := npHN_of_request store hr inert hnf inst1 spines ranges headers stages rep
      (live.request (bus := 257)
        (message := [c 59, c 75, c 56 +ₑ c 93 *ₑ k (-1), c 93, c 81, c 66, c 84]) (by decide))
    simp only [total] at normal
    rw [stageEq, code] at normal
    exact .inl normal
  · have chain := npDef_of_request store hr rigid path inst1 spines ranges closed apps linst
      lengths headers stages views rep
      (live.request (bus := 259) (message := [c 59, c 75, c 56, c 81, c 84, c 66, c 87])
        (by decide))
    have ranged := live.bound (s := splitAt 22 (k 4096 +ₑ c 84 *ₑ k (-1)) 98) (by decide)
      live.live
    simp only [splitAt, total] at chain ranged
    have limit : (cell r.cur 84).val ≤ normalizationLimit :=
      le28 (live.natBound (col := 84) (by decide)) ranged (right := 4096) (by grind)
    exact .inr ⟨_, limit, chain⟩

end VLean.K.Nested.Normal
