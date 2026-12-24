import Proof.K.Schedule
import Proof.K.Expressions.Closure

/-! A rank-zero import has an actual exporting row, even when it does
not supply a type to any term rule. Keep the checked producer separately
from its interpretation in a later declaration environment. -/

set_option autoImplicit false
namespace VLean.K
open Swirl EndToEnd ExportCore
open J0.Encoding (logOf)

/-- The three fields come from one checked producer in the same log. -/
def Produced (key : OracleCircuit) (params : Array F) (log : J0.Log) (entry : Entry) : Prop :=
  ∃ w : Witness, ∃ events route a r out bus occurrence core,
    Expressions.Batch key params w.publicValues w.heights w.traces events ∧
    UnitCompressLogged log events ∧ a ∈ key.circuit.airs ∧
    ProviderRow route a params r out events bus occurrence core ∧
    entry = route.entry params r

variable {key : OracleCircuit} {params : Array F} {p : Equiv.Perm Block}
  {seen : Finset Block} {prior : List J0.Digest} {core : J0.Digest}

theorem Schedule.produced (order : Schedule key params p seen prior)
    (keys : KeyChecks key) (stores : Stores.checkInventory key = true)
    (setup : SetupLogged params (logOf p seen)) (mem : core ∈ prior) :
    Backed (logOf p seen) (Produced key params (logOf p seen)) core := by
  obtain ⟨_, last⟩ := order.through mem
  cases last with
  | @next _ _ w _ _ _ _ _ _ _ _ _ _ _ _ batch _ _ member provider =>
    exact ⟨_, provider.core_hash setup batch.logged, w, _, _, _, _, _, _, _, _,
      batch.expressionBatch keys stores, batch.logged, member, provider, rfl⟩

theorem Schedule.producers_of_imports {w : Witness} {imports exports : Digest}
    {trace : Trace} {events : List Event} (order : Schedule key params p seen prior)
    (keys : KeyChecks key) (stores : Stores.checkInventory key = true)
    (setup : SetupLogged params (logOf p seen))
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (earlier : ∀ i ∈ importRowIndices trace, importRowCore trace i ∈ prior) :
    ImportsBacked (logOf p seen) (Produced key params (logOf p seen)) events :=
  batch.imported keys fun i hi => order.produced keys stores setup (earlier i hi)

end VLean.K
