import Proof.K.Nested.Infer.Leaves
import Proof.K.Nested.Infer.Terms
import Proof.K.Nested.Infer.Telescopes
import Proof.K.Expressions.Closure

/-! A unit request on NpInfer, NpInferLams, or NpSpine in a checked batch
denotes the corresponding nested public judgment. The three buses share
one induction on the natural value of the request height. -/

set_option autoImplicit false
namespace VLean.K.Nested.Infer
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (provider_of_request)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {block first b h : F}

theorem infer_step (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (checked : checkInfer key = true)
    (reads : Reads events d traces block first b B)
    (infer : InferBelow events B d traces block first b h)
    (lamsBelow : LamsBelow events B d traces block first b h)
    {depth e ty : F} (sent : Unit events 253 [block, first, b, h, depth, e, ty]) :
    InferMeaning B d traces depth e ty := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch checked (by decide : 253 ≠ 2) sent
  simp only [inferMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · exact sort_of_live store checks live
  · exact fvar_of_live store live
  · exact const_of_live store checks live reads
  · exact app_of_live store checks live reads infer
  · exact pi_of_live store checks live reads infer
  · exact lam_of_live store checks live reads infer
  · exact let_of_live store checks live reads infer
  · exact nat_of_live store live reads
  · exact string_of_live store live reads
  · exact lams_of_live store live reads lamsBelow

theorem lams_step (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (checked : checkLams key = true)
    (reads : Reads events d traces block first b B)
    (infer : InferBelow events B d traces block first b h)
    (lamsBelow : LamsBelow events B d traces block first b h)
    {depth vs e ds j ty : F} (sent : Unit events 419 [block, first, b, h, depth, vs, e, ds, j, ty]) :
    LamsMeaning B d traces depth vs e ds j ty := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch checked (by decide : 419 ≠ 2) sent
  simp only [lamsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · exact lams_nil_of_live store checks live infer
  · exact lams_cons_of_live store checks live reads infer lamsBelow

theorem spine_step (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (checked : checkSpine key = true)
    (reads : Reads events d traces block first b B)
    (infer : InferBelow events B d traces block first b h)
    (spineBelow : SpineBelow events B d traces block first b h)
    {depth ty args j : F} (sent : Unit events 254 [block, first, b, h, depth, ty, args, j]) :
    SpineMeaning B d traces depth ty args j := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch checked (by decide : 254 ≠ 2) sent
  simp only [spineMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · exact spine_nil_of_live store live
  · exact spine_cons_of_live store checks live reads infer spineBelow

/-- All three conclusions for a fixed certificate key and bundle at a given
height. Each row proof obtains its recursive premises from strictly smaller
heights of these same three predicates. -/
structure AtHeight (ev : List Event) (B : Bundle) (d : Decoders) (traces : List (Option Trace))
    (block first bundle height : F) : Prop where
  infer : ∀ {depth e ty}, Unit ev 253 [block, first, bundle, height, depth, e, ty] →
    InferMeaning B d traces depth e ty
  lams : ∀ {depth vs e ds j ty}, Unit ev 419 [block, first, bundle, height, depth, vs, e, ds, j, ty] →
    LamsMeaning B d traces depth vs e ds j ty
  spine : ∀ {depth ty args j}, Unit ev 254 [block, first, bundle, height, depth, ty, args, j] →
    SpineMeaning B d traces depth ty args j

theorem readsAtHeight (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first b B) :
    AtHeight events B d traces block first b h := by
  obtain ⟨⟨inferChecked, lamsChecked⟩, spineChecked⟩ :=
    (Bool.and_eq_true_iff.mp inventory).imp_left Bool.and_eq_true_iff.mp
  induction rank : h.val using Nat.strong_induction_on generalizing h with
  | ind _ ih =>
    have infer : InferBelow events B d traces block first b h :=
      fun lt sent => (ih _ (rank ▸ lt) rfl).infer sent
    have lamsBelow : LamsBelow events B d traces block first b h :=
      fun lt sent => (ih _ (rank ▸ lt) rfl).lams sent
    have spineBelow : SpineBelow events B d traces block first b h :=
      fun lt sent => (ih _ (rank ▸ lt) rfl).spine sent
    exact ⟨infer_step store checks inferChecked reads infer lamsBelow,
      lams_step store checks lamsChecked reads infer lamsBelow,
      spine_step store checks spineChecked reads infer spineBelow⟩

theorem npInfer_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first b B)
    {depth e ty : F} (sent : Unit events 253 [block, first, b, h, depth, e, ty]) :
    InferMeaning B d traces depth e ty :=
  (readsAtHeight store checks inventory reads).infer sent

theorem npInferLams_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first b B)
    {depth vs e ds j ty : F} (sent : Unit events 419 [block, first, b, h, depth, vs, e, ds, j, ty]) :
    LamsMeaning B d traces depth vs e ds j ty :=
  (readsAtHeight store checks inventory reads).lams sent

theorem npSpine_of_request (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d traces block first b B)
    {depth ty args j : F} (sent : Unit events 254 [block, first, b, h, depth, ty, args, j]) :
    SpineMeaning B d traces depth ty args j :=
  (readsAtHeight store checks inventory reads).spine sent

theorem readsInference_of_checked_batch {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (checks : HelperChecks key) (inventory : checkInventory key = true)
    (reads : Reads events d witness.traces block first b B) :
    AtHeight events B d witness.traces block first b h :=
  let exprBatch := batch.expressionBatch keyChecks stores
  readsAtHeight ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch checks.levels arrays d⟩
    checks inventory reads

end VLean.K.Nested.Infer
