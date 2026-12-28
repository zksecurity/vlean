import Proof.K.Nested.Occur.IndMember
import Proof.K.Nested.Occur.Neq
import Proof.K.Nested.Occur.LevelRange
import Proof.K.Nested.Occur.Depth
import Proof.K.Nested.Occur.Scope
import Proof.K.Nested.Occur.Bounds
import Proof.K.Nested.Occur.Bound
import Proof.K.Nested.Occur.Collections
import Proof.K.Nested.Occur.Mention
import Proof.K.Expressions.Closure

/-! Checked K unit-request semantics for all sixteen buses in
`docs/nested-public/occur.md`. These theorems use the shared expression,
level and array readers. The occurrence and mention theorems take unit
IndMember reads, which the checked IndMember inventory supplies for an
injective slot decoder. Level range and inequality specify decoder
agreement at their actual unit reads. Literal inequality uses digest
agreement at ExprHash requests. -/

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open CoreSoundness (Names level)
open Shift (readTerm readTerms)
open Core.Families.Nested.PublicCheck (mentionsAny piDomainsMention)

variable {key : OracleCircuit} {params : Array F} {events : List Event} {d : Decoders}
  {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
  {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}

theorem npBOcc_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkBOcc key = true) (names : Names) {e i b : F}
    (sent : ((186, [e, i, b]), (1 : F)) ∈ events) :
    b = bit ((readTerm names d witness.traces e).hasLooseBVarB i.val) :=
  npBOcc_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked names sent

theorem npOcc_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkOcc key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d witness.traces))
    (names : Names) (injective : Function.Injective names.constant) {e xs lo hi b : F}
    (sent : ((181, [e, xs, lo, hi, b]), (1 : F)) ∈ events) :
    b = bit ((readTerm names d witness.traces e).nestOcc (readNames names d witness.traces xs) lo.val hi.val) :=
  npOcc_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked members names injective sent

theorem npOccAny_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkOccAny key = true) (occ : checkOcc key = true) (get : Arrays.checkGet key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d witness.traces))
    (names : Names) (injective : Function.Injective names.constant) {es xs lo hi j b : F}
    (sent : ((182, [es, xs, lo, hi, j, b]), (1 : F)) ∈ events) :
    b = bit (((readTerms names d witness.traces es).drop j.val).any
      (ConLeche.Expr.nestOcc (readNames names d witness.traces xs) lo.val hi.val)) :=
  npOccAny_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked occ get members names injective sent

theorem npPiDomsOcc_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkPiDomsOcc key = true) (occ : checkOcc key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d witness.traces))
    (names : Names) (injective : Function.Injective names.constant) {e xs lo hi n b : F}
    (sent : ((185, [e, xs, lo, hi, n, b]), (1 : F)) ∈ events) :
    b = bit (ConLeche.Expr.piDomsOcc (readNames names d witness.traces xs) lo.val hi.val n.val
      (readTerm names d witness.traces e)) :=
  npPiDomsOcc_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked occ members names injective sent

theorem npMent_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkMent key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d witness.traces)) {e xs b : F}
    (sent : ((183, [e, xs, b]), (1 : F)) ∈ events) :
    b = bit (mentionsAny (readSlots d witness.traces xs) (readExpr d witness.traces e)) :=
  npMent_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked members sent

theorem npPiDomMent_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkPiDomMent key = true) (ment : checkMent key = true)
    (members : IndMemberReads events d.slot (Arrays.readArray d witness.traces)) {e xs b : F}
    (sent : ((184, [e, xs, b]), (1 : F)) ∈ events) :
    b = bit (piDomainsMention (readSlots d witness.traces xs) (readExpr d witness.traces e)) :=
  npPiDomMent_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked ment members sent

theorem npDepth_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkDepth key = true) (names : Names) {e n : F}
    (sent : ((187, [e, n]), (1 : F)) ∈ events) :
    n.val = (readTerm names d witness.traces e).depth :=
  npDepth_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked names sent

theorem npWsc_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkWsc key = true) (names : Names) {e depth : F}
    (sent : ((188, [e, depth]), (1 : F)) ∈ events) :
    ConLeche.Expr.WScoped depth.val (readTerm names d witness.traces e) :=
  npWsc_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked names sent

theorem npWscA_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkWscA key = true) (wsc : checkWsc key = true) (get : Arrays.checkGet key = true)
    (names : Names) {xs depth j : F} (sent : ((189, [xs, depth, j]), (1 : F)) ∈ events) :
    ∀ x ∈ (readTerms names d witness.traces xs).drop j.val, ConLeche.Expr.WScoped depth.val x :=
  npWscA_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked wsc get names sent

theorem npLBB_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkLBB key = true) (names : Names) {e depth : F}
    (sent : ((194, [e, depth]), (1 : F)) ∈ events) :
    (readTerm names d witness.traces e).looseBVarsBounded depth.val = true :=
  npLBB_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked names sent

theorem npNoFv_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkNoFv key = true) (names : Names) {e : F}
    (sent : ((195, [e]), (1 : F)) ∈ events) :
    (readTerm names d witness.traces e).hasFvar = false :=
  npNoFv_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked names sent

theorem npScopeA_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkScopeA key = true) (get : Arrays.checkGet key = true)
    (names : Names) {xs depth j : F} (sent : ((196, [xs, depth, j]), (1 : F)) ∈ events) :
    ∀ x ∈ (readTerms names d witness.traces xs).drop j.val, x.bvarB = 0 ∧ x.fvarB ≤ depth.val :=
  npScopeA_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked get names sent

theorem npLvIn_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (levels : Levels.checkAir key = true) (checked : checkLvIn key = true)
    (names : Names) {l lo hi : F} (sent : ((191, [l, lo, hi]), (1 : F)) ∈ events) :
    (level names (Levels.read witness.traces l)).allParamsDefined (paramNames names lo.val hi.val) = true :=
  npLvIn_of_request (batch.expressionBatch keyChecks stores) levels checked names sent

theorem npLvInA_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true)
    (levels : Levels.checkAir key = true)
    (concat : Nested.Levels.checkLConcat key = true)
    (lv : checkLvIn key = true) (checked : checkLvInA key = true)
    (names : Names) {us lo hi : F} (sent : ((192, [us, lo, hi]), (1 : F)) ∈ events) :
    ((Arrays.readLevels witness.traces us).map (level names)).all
      (ConLeche.Level.allParamsDefined (paramNames names lo.val hi.val)) = true :=
  npLvInA_of_request (batch.expressionBatch keyChecks stores) levels arrays concat lv checked names sent

theorem npLpIn_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (levels : Levels.checkAir key = true) (concat : Nested.Levels.checkLConcat key = true)
    (lv : checkLvIn key = true) (lva : checkLvInA key = true) (checked : checkLpIn key = true)
    (readings : LevelRangeReads d witness.traces events)
    (names : Names) {e lo hi : F} (sent : ((190, [e, lo, hi]), (1 : F)) ∈ events) :
    (readTerm names d witness.traces e).allLevelParamsDefined (paramNames names lo.val hi.val) = true :=
  npLpIn_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    levels concat lv lva checked readings names sent

theorem npNeq_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkNeq key = true)
    (levels : Levels.checkAir key = true)
    (clNeq : Nested.Levels.checkClNeq key = true) (lConcat : Nested.Levels.checkLConcat key = true)
    (lvNeq : Nested.Levels.checkNpLvNeqA key = true) (reads : LevelNeqReads d witness.traces events)
    (names : Names) (slotsInjective : Function.Injective (fun s => names.constant (d.slot s)))
    (paramsInjective : Function.Injective names.levelParam) (digest : ConLeche.Literal → List F)
    (hash : LiteralHashReads events (readTerm names d witness.traces) digest) {x y : F}
    (sent : ((193, [x, y]), (1 : F)) ∈ events) :
    (readTerm names d witness.traces x == readTerm names d witness.traces y) = false :=
  npNeq_of_request ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked levels clNeq lConcat lvNeq reads names slotsInjective paramsInjective digest hash sent

/-- The checked IndMember providers supply the membership premise of the
occurrence and mention theorems under an injective slot reading. -/
theorem indMemberReads_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (expressions : Expressions.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (agrees : d.Agrees witness.traces events)
    (checked : checkIndMember key = true) (injective : Function.Injective d.slot) :
    IndMemberReads events d.slot (Arrays.readArray d witness.traces) :=
  indMemberReads_of_inventory ⟨batch.expressionBatch keyChecks stores, expressions, arrays, agrees⟩
    checked injective

end VLean.K.Nested.Occur
