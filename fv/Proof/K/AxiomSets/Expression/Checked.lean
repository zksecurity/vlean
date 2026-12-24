import Proof.K.AxiomSets.Expression

/-! The AXSET bound in a production checked batch. The checked witness gives
the evaluation, the balance and the logged compressions, and the prepared K
setup gives both setup facts, so the hypotheses of `references_of_request`
hold together there. -/

set_option autoImplicit false
attribute [local irreducible] VLean.K.setupParams
namespace VLean.K.AxiomSets.Expression

open Swirl Expressions EndToEnd
open J0.Encoding (logOf)

/-- Every layout inventory assumed by the bound. -/
def checkLayouts (key : OracleCircuit) : Bool :=
  Stores.checkInventory key && Expressions.checkInventory key &&
    Expression.checkInventory key && AxiomSets.checkInventory key &&
    checkStoreOrder key && Union.checkPrefixOrder key && Union.checkRequests key

set_option maxHeartbeats 0 in
#guard Generated.candidateCircuit.any checkLayouts

variable {key : OracleCircuit} {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness}
  {imports exports : Digest} {events : List Event} {trace : Trace} {pub : Public}
  {d : Decoders} {bound : List J0.Digest}

theorem references_of_checked (check : KeyChecks key)
    (stores : Stores.checkInventory key = true)
    (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (prepared : Prepared K.setupParams pub p seen) (good : ¬J0.Bad (logOf p seen))
    (batch : CheckedBatch key (pub.setup.params .K) p seen w imports exports events trace)
    {id kind x y z lbr fvb lpb ax : F}
    (sent : ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
    (below : Union.OpensBelow events (logOf p seen) ax bound) :
    ReferencesWith (SlotBelow d events (logOf p seen) bound) (OwnerSlot d events)
      (readExpr d w.traces id) := by
  have checked : Batch key (pub.setup.params .K) w.publicValues w.heights w.traces events := by
    refine ⟨check.decoded, stores, batch.evaluation, _, batch.balance, ?_⟩
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact check.compressBus
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  exact references_of_request checked exprs sites inventory order prefixOrder requests
    (setup_of_run run le) (Union.empty_signed_of_run run le) batch.logged good sent below

theorem kept_of_checked (check : KeyChecks key)
    (stores : Stores.checkInventory key = true)
    (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (prepared : Prepared K.setupParams pub p seen) (good : ¬J0.Bad (logOf p seen))
    (batch : CheckedBatch key (pub.setup.params .K) p seen w imports exports events trace)
    {id kind x y z lbr fvb lpb ax : F}
    (sent : ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
    (below : Union.OpensBelow events (logOf p seen) ax bound) :
    CoreSoundness.Locality.Kept (SlotBelow d events (logOf p seen) bound)
      (readExpr d w.traces id) :=
  (references_of_checked check stores exprs sites inventory order prefixOrder requests prepared
    good batch sent below).kept

end VLean.K.AxiomSets.Expression
