import Proof.K.Instantiation
import Proof.K.Expressions.Closure
import Proof.K.Expressions.Digest

/-! The unit Inst requests of an accepted batch of the checked production
kernel, on the expressions of its stores and on their digest readings. -/

set_option autoImplicit false
namespace VLean.K.Instantiation
open Swirl Expressions

variable {key : OracleCircuit} {params : Array F} {p : Equiv.Perm EndToEnd.Block}
  {seen : Finset EndToEnd.Block} {w : EndToEnd.Witness} {imports exports : EndToEnd.Digest}
  {events : List Event} {trace : Trace} {d : Decoders} {readArray : F → List VLean.Expr}
  {e s k out : F}

/-- Every unit Inst request of a checked batch of the production kernel is
an instance of `Core.Inst`. The key is the checked decoding of the generated
kernel slots, in `keyChecks`. -/
theorem inst_of_checked_batch (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (agrees : d.Agrees w.traces events)
    (arrays : ArrayReads events readArray) (gets : GetReads events (readExpr d w.traces) readArray)
    (sent : UnitRequest events e s k out) :
    Core.Inst (readExpr d w.traces e) (readArray s) k.val (readExpr d w.traces out) :=
  inst_of_request (batch.expressionBatch keyChecks stores) checked exprChecked agrees arrays gets
    sent

/-- The same instance on the digest reader, when the digests of the source
and of the result open to the stored expressions. -/
theorem inst_of_digests {log : J0.Log} {refs : References} {source result : J0.Digest}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (stores : Stores.checkInventory key = true)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (agrees : d.Agrees w.traces events)
    (arrays : ArrayReads events readArray) (gets : GetReads events (readExpr d w.traces) readArray)
    (sent : UnitRequest events e s k out)
    (sourceReads : Reads log refs source (readExpr d w.traces e))
    (resultReads : Reads log refs result (readExpr d w.traces out)) :
    Core.Inst (readDigest log refs source) (readArray s) k.val (readDigest log refs result) := by
  rw [sourceReads.eq, resultReads.eq]
  exact inst_of_checked_batch keyChecks batch stores checked exprChecked agrees arrays gets sent

end VLean.K.Instantiation
