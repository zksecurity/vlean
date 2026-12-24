import Proof.K.Nested.Occur.Bound
import Proof.K.Nested.Occur.Collections
import Proof.K.Nested.Occur.Mention

/-! Checked K unit-request semantics for the occurrence and mention walks in
`docs/nested-public/occur.md`. The external IndMember read is stated at its
actual bus 46 requests. The array lookup uses the checked K Get inventory. -/

set_option autoImplicit false
namespace VLean.K.Nested.Occur
open Swirl Expressions
open CoreSoundness (Names)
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

end VLean.K.Nested.Occur
