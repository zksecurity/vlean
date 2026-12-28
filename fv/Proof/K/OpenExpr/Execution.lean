import Proof.K.OpenExpr
import Proof.K.Derivation

/-! Obtain the digest derivation from the shared setup execution and
the accepted kernel batch's own compression log. -/

set_option autoImplicit false
namespace VLean.K.OpenExpr
open Swirl
open EndToEnd (Block Digest Witness forward providerEvent)
open J0.Encoding (logOf)
attribute [local irreducible] setupParams SetupData.literals SetupData.steps SetupData.roots

theorem meaning_of_checked_batch {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {start finish seen : Finset Block} {w : Witness}
    {imports exports : Digest} {events : List Event} {trace : Trace}
    {id bound : F} {digest : J0.Digest}
    (keyChecks : KeyChecks key)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (setup : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (seenSetup : finish ⊆ seen)
    (stores : Stores.checkInventory key = true)
    (checked : checkInventory key = true) (exprChecked : Expressions.checkInventory key = true)
    (hashChecked : checkHashInventory key = true) (ownersChecked : checkOwnerInventory key = true)
    (sent : UnitRequest events id bound digest) : Meaning (logOf p seen) events id bound digest := by
  obtain ⟨_, replay⟩ := ExportCore.setupReplay_of_mem_support setup seenSetup
  have evaluated : Expressions.Batch key params w.publicValues w.heights w.traces events := by
    refine ⟨keyChecks.decoded, stores, batch.evaluation, _, batch.balance, ?_⟩
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact keyChecks.compressBus
  exact meaning_of_request evaluated checked exprChecked hashChecked ownersChecked
    (seeds_of_replay replay) batch.logged sent

end VLean.K.OpenExpr
