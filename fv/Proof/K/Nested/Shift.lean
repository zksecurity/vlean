import Proof.K.Nested.Shift.Leaves
import Proof.K.Expressions.Closure

/-! Unit requests for the NpInst1 and NpInstL rules in
`docs/nested-public/shift.md`, using the same store readings as K's
ordinary instantiation and nested application proofs.

The NpInstL hit rules use the meanings of NpTake and ArrayReverse at
their unit requests. These meanings are explicit inputs. The other
shift buses (NpLift, NpInstLift, NpDrop, NpAbs1, NpAbsPre, NpLInst, NpMap,
NpCloseT, NpCloseL, and NpRange) have separate provider inventories. -/

set_option autoImplicit false
namespace VLean.K.Nested.Shift
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)
open CoreSoundness (Names term)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders}

theorem npInst1_of_request (store : Store key params pvs heights traces events d)
    (checked : checkOne key = true) (names : Names) {e v depth out : F}
    (sent : ((165, [e, v, depth, out]), (1 : F)) ∈ events) :
    readTerm names d traces out =
      (readTerm names d traces e).instantiate1 (readTerm names d traces v) depth.val := by
  change Meaning .one names d traces e v depth out
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e v depth out with
  | ind _ ih =>
    obtain ⟨m, among, row, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 165 ≠ 2) sent
    simp only [oneMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [oneEq, oneGt, below, same, skip, literal, compound, Site.member,
        Site.message, oneGtSite, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · exact oneEq_of_live store live
    · exact oneGt_of_live store live
    · exact below_of_live store live rfl
    · exact same_of_live store (by decide) live rfl
    · exact skip_of_live store live rfl
    · exact same_of_live store (by decide) live rfl
    · exact same_of_live store (by decide) live rfl
    · exact literal_of_live store live rfl
    all_goals
      first
      | refine binary_of_live store (by decide) live ?_
      | refine let_of_live store live ?_
      | refine proj_of_live store live ?_
      intro old new k smaller request
      exact ih _ (rank ▸ smaller) request rfl

theorem npInstL_of_request (store : Store key params pvs heights traces events d)
    (checked : checkList key = true) (get : Arrays.checkGet key = true)
    (takeReads : TakeReads events (Arrays.readArray d traces))
    (reverseReads : ReverseReads events (Arrays.readArray d traces))
    (names : Names) {e vs depth out : F} (sent : ((166, [e, vs, depth, out]), (1 : F)) ∈ events) :
    readTerm names d traces out =
      (readTerm names d traces e).instantiateList (readTerms names d traces vs) depth.val := by
  change Meaning .list names d traces e vs depth out
  induction len : (Arrays.readArray d traces vs).length using Nat.strong_induction_on
      generalizing e vs depth out with
  | ind _ shorter =>
    induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
        generalizing e depth out with
    | ind _ ih =>
      obtain ⟨m, among, row, live, message⟩ :=
        provider_of_request store.batch checked (by decide : 166 ≠ 2) sent
      simp only [listMembers, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [listHit, listHigh, listFvHit, listVar, below, same, skip, literal,
          compound, Site.member, Site.message, hitSite, highSite, fvHitSite,
          List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl⟩ := message
      · exact below_of_live store live rfl
      · refine listHit_of_live store get takeReads live ?_
        intro x p k result small request
        exact shorter _ (len ▸ small) request rfl
      · exact listHigh_of_live store live
      · exact same_of_live store (by decide) live rfl
      · exact skip_of_live store live rfl
      · exact same_of_live store (by decide) live rfl
      · exact same_of_live store (by decide) live rfl
      · exact literal_of_live store live rfl
      all_goals
        first
        | exact listFvHit_of_live store get reverseReads live
        | refine binary_of_live store (by decide) live ?_
        | refine let_of_live store live ?_
        | refine proj_of_live store live ?_
      all_goals
        intro old new k smaller request
        exact ih _ (rank ▸ smaller) request rfl

section Checked

variable {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}

/-- NpInst1 on a unit request of a checked production batch. -/
theorem npInst1_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkOne key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {e v depth out : F}
    (sent : ((165, [e, v, depth, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      (readTerm names d witness.traces e).instantiate1 (readTerm names d witness.traces v) depth.val :=
  npInst1_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩ checked names sent

/-- NpInstL on a unit request of a checked production batch, with the
prefix and reversal reads on that batch's expression arrays. -/
theorem npInstL_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (checked : checkList key = true) (get : Arrays.checkGet key = true)
    (agrees : d.Agrees witness.traces events)
    (takeReads : TakeReads events (Arrays.readArray d witness.traces))
    (reverseReads : ReverseReads events (Arrays.readArray d witness.traces))
    (names : Names) {e vs depth out : F} (sent : ((166, [e, vs, depth, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      (readTerm names d witness.traces e).instantiateList (readTerms names d witness.traces vs) depth.val :=
  npInstL_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked get takeReads reverseReads names sent

end Checked

/-- When the ordinary Spec instantiation relation applies to the same
decoded single substitution, the two result readings agree in con-leche. -/
theorem npInst1_agrees_with_inst (store : Store key params pvs heights traces events d)
    (checked : checkOne key = true) (names : Names) {e v depth out coreOut : F}
    (sent : ((165, [e, v, depth, out]), (1 : F)) ∈ events)
    (inst : Core.Inst (readExpr d traces e) [readExpr d traces v] depth.val
      (readExpr d traces coreOut)) :
    readTerm names d traces out = readTerm names d traces coreOut :=
  (npInst1_of_request store checked names sent).trans (CoreSoundness.instOne inst names id).symm

/-- When the ordinary Spec instantiation relation applies to the same
decoded list substitution, the two result readings agree in con-leche. -/
theorem npInstL_agrees_with_inst (store : Store key params pvs heights traces events d)
    (checked : checkList key = true) (get : Arrays.checkGet key = true)
    (takeReads : TakeReads events (Arrays.readArray d traces))
    (reverseReads : ReverseReads events (Arrays.readArray d traces))
    (names : Names) {e vs depth out coreOut : F} (sent : ((166, [e, vs, depth, out]), (1 : F)) ∈ events)
    (inst : Core.Inst (readExpr d traces e) (Arrays.readArray d traces vs) depth.val
      (readExpr d traces coreOut)) :
    readTerm names d traces out = readTerm names d traces coreOut :=
  (npInstL_of_request store checked get takeReads reverseReads names sent).trans
    (CoreSoundness.substitutionAgreement names id _ _ _ _ inst).symm

end VLean.K.Nested.Shift
