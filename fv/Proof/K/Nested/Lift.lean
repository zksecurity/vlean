import Proof.K.Nested.Lift.Leaves

/-! The NpLift, NpInstLift and NpRange rules in `docs/nested-public/shift.md`
on the shared K expressions and arrays. Each compound provider is interpreted
by descent on the decoded source expression. The NpInstLift hit uses the
proved NpLift meaning at its lift request on the checked array entry. -/

set_option autoImplicit false
namespace VLean.K.Nested.Lift
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open CoreSoundness (Names term)
open Shift (readTerm readTerms)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem npLift_of_request (store : Store key params pvs heights traces events d)
    (checked : checkLift key = true) (names : Names) {e amount cutoff out : F}
    (sent : ((167, [e, amount, cutoff, out]), (1 : F)) ∈ events) :
    readTerm names d traces out = (readTerm names d traces e).liftLooseBVars amount.val cutoff.val := by
  change Meaning .lift names d traces e amount 0 cutoff out
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e amount cutoff out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 167 ≠ 2) sent
    simp only [liftMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [liftVar, liftVarSite, below, same, skip, literal, compound, Site.member,
        Walk.message, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · exact liftVar_of_live store live
    · exact below_of_live store (.inl rfl) live rfl
    · exact same_of_live store (.inl rfl) (by decide) live rfl
    · exact skip_of_live store (.inl rfl) live rfl
    · exact same_of_live store (.inl rfl) (by decide) live rfl
    · exact same_of_live store (.inl rfl) (by decide) live rfl
    · exact literal_of_live store (.inl rfl) live rfl
    all_goals
      first
      | refine binary_of_live store (by decide) live ?_
      | refine let_of_live store live ?_
      | refine proj_of_live store live ?_
      intro old new depth smaller request
      exact ih _ (rank ▸ smaller) request rfl

theorem npInstLift_of_request (store : Store key params pvs heights traces events d)
    (liftChecked : checkLift key = true) (checked : checkInstLift key = true)
    (get : Arrays.checkGet key = true) (names : Names) {e vs depth out : F}
    (sent : ((168, [e, vs, depth, out]), (1 : F)) ∈ events) :
    readTerm names d traces out =
      (readTerm names d traces e).instantiateLift (readTerms names d traces vs) depth.val := by
  change Meaning .instLift names d traces e vs 0 depth out
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e depth out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 168 ≠ 2) sent
    simp only [instMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [instHit, instHigh, instHitSite, instHighSite, below, same, skip, literal,
        compound, Site.member, Walk.message, List.map_cons, List.map_nil, total,
        List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · exact below_of_live store (.inr rfl) live rfl
    · exact instHit_of_live store get live (npLift_of_request store liftChecked names)
    · exact instHigh_of_live store live
    · exact same_of_live store (.inr rfl) (by decide) live rfl
    · exact skip_of_live store (.inr rfl) live rfl
    · exact same_of_live store (.inr rfl) (by decide) live rfl
    · exact same_of_live store (.inr rfl) (by decide) live rfl
    · exact literal_of_live store (.inr rfl) live rfl
    all_goals
      first
      | refine binary_of_live store (by decide) live ?_
      | refine let_of_live store live ?_
      | refine proj_of_live store live ?_
      intro old new depth smaller request
      exact ih _ (rank ▸ smaller) request rfl

theorem npRange_of_request (store : Store key params pvs heights traces events d)
    (checked : checkRange key = true) (names : Names) {e start count cursor out : F}
    (sent : ((418, [e, start, count, cursor, out]), (1 : F)) ∈ events) :
    readTerm names d traces out =
      (readTerm names d traces e).abstractRange start.val count.val cursor.val := by
  change Meaning .range names d traces e start count cursor out
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e cursor out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 418 ≠ 2) sent
    simp only [rangeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [rangeSkip, rangeKeep, rangeHit, rangeZero, rangeSkipSite, rangeKeepSite,
        rangeHitSite, rangeZeroSite, compound, Site.member, Walk.message, List.map_cons,
        List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message
    · exact rangeSkip_of_live store live
    · exact rangeKeep_of_live store live
    · exact rangeHit_of_live store live
    all_goals try exact rangeZero_of_live live
    all_goals
      first
      | refine binary_of_live store (by decide) live ?_
      | refine let_of_live store live ?_
      | refine proj_of_live store live ?_
      intro old new cursor smaller request
      exact ih _ (rank ▸ smaller) request rfl

section Checked

variable {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}

theorem npLift_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkLift key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {e amount cutoff out : F}
    (sent : ((167, [e, amount, cutoff, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      (readTerm names d witness.traces e).liftLooseBVars amount.val cutoff.val :=
  npLift_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩ checked names sent

theorem npInstLift_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (liftChecked : checkLift key = true) (checked : checkInstLift key = true)
    (get : Arrays.checkGet key = true) (agrees : d.Agrees witness.traces events)
    (names : Names) {e vs depth out : F}
    (sent : ((168, [e, vs, depth, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      (readTerm names d witness.traces e).instantiateLift (readTerms names d witness.traces vs) depth.val :=
  npInstLift_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    liftChecked checked get names sent

theorem npRange_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkRange key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {e start count cursor out : F}
    (sent : ((418, [e, start, count, cursor, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      (readTerm names d witness.traces e).abstractRange start.val count.val cursor.val :=
  npRange_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩ checked names sent

end Checked

/-- Ordinary abstraction agrees with NpRange on the same decoded inputs
when ordinary abstraction's output has the required free-variable bound. -/
theorem npRange_agrees_with_abs (store : Store key params pvs heights traces events d)
    (checked : checkRange key = true) (names : Names) {e start count cursor out coreOut : F}
    (sent : ((418, [e, start, count, cursor, out]), (1 : F)) ∈ events) (xs : List VLean.Expr)
    (len : xs.length = count.val)
    (abs : Core.Abs (readExpr d traces e) xs start.val cursor.val (readExpr d traces coreOut))
    (bound : (readExpr d traces coreOut).fvb ≤ start.val) :
    readTerm names d traces out = readTerm names d traces coreOut := by
  have result := CoreSoundness.rangeAbstraction names start.val cursor.val _ _ xs abs bound
  rw [len] at result
  exact (npRange_of_request store checked names sent).trans result.symm

end VLean.K.Nested.Lift
