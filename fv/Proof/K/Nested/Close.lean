import Proof.K.Nested.Close.Map
import Proof.K.Nested.Close.Check

/-! Checked unit requests for the remaining shift families in
`docs/nested-public/shift.md`. The two close buses use the existing
`closeAt` accumulator, which recovers con-leche's telescope and lambda
closing at index zero. NpMap uses positional universe names for K22. -/
set_option autoImplicit false
namespace VLean.K.Nested.Close
open Swirl Expressions
open CoreSoundness (Names)
open Shift (readTerm readTerms)
open Core.Families.Nested.PublicCheck (closeAt closeAt_tele closeAt_lams)

variable {key : OracleCircuit} {params : Array F} {events : List Event} {d : Decoders}
  {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block} {witness : EndToEnd.Witness}
  {imports exports : EndToEnd.Digest} {trace : Trace}

theorem npAbs1_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkAbs key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {e i depth out : F}
    (sent : ((170, [e, i, depth, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out = (readTerm names d witness.traces e).abstract1 i.val depth.val :=
  npAbs1_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩ checked names sent

theorem npAbsPre_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkPre key = true)
    (abs : checkAbs key = true) (range : Lift.checkRange key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {n cursor e out : F}
    (sent : ((171, [n, cursor, e, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      ConLeche.Expr.abstractPrefix n.val cursor.val (readTerm names d witness.traces e) :=
  npAbsPre_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked abs range names sent

theorem npDrop_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkDrop key = true)
    (inst : Shift.checkOne key = true) (levels : Levels.checkAir key = true)
    (names : Names) {e n out : F}
    (sent : ((169, [e, n, out]), (1 : F)) ∈ events) :
    readTerm names (Arrays.withLevels d witness.traces) witness.traces out =
      ConLeche.Expr.dropVars n.val
        (readTerm names (Arrays.withLevels d witness.traces) witness.traces e) := by
  let exprBatch := batch.expressionBatch keyChecks stores
  exact npDrop_of_request ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch levels arrays d⟩
    checked inst levels rfl names sent

theorem npCloseT_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkClose key false = true)
    (get : Arrays.checkGet key = true) (range : Lift.checkRange key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {ds j i body out : F}
    (sent : ((172, [ds, j, i, body, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      closeAt false i.val j.val ((readTerms names d witness.traces ds).drop j.val)
        (readTerm names d witness.traces body) :=
  npClose_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    false checked get range names sent

theorem npCloseL_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkClose key true = true)
    (get : Arrays.checkGet key = true) (range : Lift.checkRange key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {ds j i body out : F}
    (sent : ((173, [ds, j, i, body, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      closeAt true i.val j.val ((readTerms names d witness.traces ds).drop j.val)
        (readTerm names d witness.traces body) :=
  npClose_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    true checked get range names sent

theorem npCloseT_at_zero (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkClose key false = true)
    (get : Arrays.checkGet key = true) (range : Lift.checkRange key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {ds i body out : F}
    (sent : ((172, [ds, 0, i, body, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      ConLeche.closeTelescope (readTerms names d witness.traces ds) i.val
        (readTerm names d witness.traces body) := by
  simpa only [show (0 : F).val = 0 from rfl, List.drop_zero, closeAt_tele] using
    npCloseT_of_checked_batch keyChecks batch stores expressions arrays checked get range agrees names sent

theorem npCloseL_at_zero (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checked : checkClose key true = true)
    (get : Arrays.checkGet key = true) (range : Lift.checkRange key = true)
    (agrees : d.Agrees witness.traces events) (names : Names) {ds i body out : F}
    (sent : ((173, [ds, 0, i, body, out]), (1 : F)) ∈ events) :
    readTerm names d witness.traces out =
      ConLeche.closeLams (readTerms names d witness.traces ds) i.val
        (readTerm names d witness.traces body) := by
  simpa only [show (0 : F).val = 0 from rfl, List.drop_zero, closeAt_lams] using
    npCloseL_of_checked_batch keyChecks batch stores expressions arrays checked get range agrees names sent

theorem npMap_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checks : MapChecks key)
    (constant : Nat → ConLeche.Name) {op n1 n2 n3 ea la xs ys : F}
    (sent : ((175, [op, n1, n2, n3, ea, la, xs, ys]), (1 : F)) ∈ events) :
    MapMeaning constant (Arrays.withLevels d witness.traces) witness.traces op n1 n2 n3 ea la xs ys := by
  let exprBatch := batch.expressionBatch keyChecks stores
  exact npMap_of_request ⟨exprBatch, expressions, arrays, Arrays.agrees exprBatch checks.levels arrays d⟩
    checks constant sent

/-- The initial indexed request reads con-leche's indexed lift or hole map. -/
theorem npMap_indexed_at_zero (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true) (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (checks : MapChecks key)
    (constant : Nat → ConLeche.Name) {op n1 ea la xs ys : F}
    (indexed : op = 3 ∨ op = 12)
    (empty : Arrays.readArray (Arrays.withLevels d witness.traces) witness.traces ea = [])
    (sent : ((175, [op, n1, 0, 0, ea, la, xs, ys]), (1 : F)) ∈ events) :
    readTerms (Substitution.positionalNames constant) (Arrays.withLevels d witness.traces) witness.traces ys =
      (readTerms (Substitution.positionalNames constant) (Arrays.withLevels d witness.traces) witness.traces xs).mapIdx
        (indexedElement op n1.val) := by
  simpa [MapMeaning, indexed, List.mapIdx, readTerms, empty, show (0 : F).val = 0 from rfl] using
    (npMap_of_checked_batch (d := d) keyChecks batch stores expressions arrays checks constant sent)

end VLean.K.Nested.Close
