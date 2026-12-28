import Proof.K.ExportCore
import Proof.K.ExportCore.Execution

/-! Local induction step for the kernel. A proof for one provider row
can use the batch's full evaluation and the meaning of its imports. CORE
authentication, routing and induction across batches are discharged here. -/

set_option autoImplicit false
namespace VLean.K
open Swirl EndToEnd ExportCore
open J0.Encoding (logOf)

/-- Each exported entry must satisfy the interpretation on the same
three fields used at every later import. Rows may consult all of the
other tables through the balanced events of this evaluation. -/
def ValidProviders (key : OracleCircuit) (params : Array F) (log : J0.Log)
    (valid : Entry → Prop) : Prop :=
  ∀ (imports exports : Digest) (heights : List (Option Nat)) (traces : List (Option Trace))
    (events boundary : List Event),
    evaluate key.circuit params (kernelPVs imports exports) heights traces = some events →
    Balanced (events ++ boundary) → (∀ e ∈ boundary, e.1.1 = 2) →
    UnitCompressLogged log events → ImportsBacked log valid events →
    ∀ route air r out bus occurrence core,
      air ∈ key.circuit.airs → ProviderRow route air params r out events bus occurrence core →
      valid (route.entry params r)

theorem ValidProviders.preserves {key : OracleCircuit} {params : Array F} {log : J0.Log}
    {valid : Entry → Prop} (rows : ValidProviders key params log valid)
    (check : KeyChecks key) (inventory : ExportCore.checkInventory key = true)
    (setup : ExportCore.SetupLogged params log) :
    PreservesEntries key params log valid := by
  intro imports exports heights traces events boundary eval balanced external logged prior core request
  have serve (bus : Nat) (i : F) (kind : bus = 45 ∨ bus = 120)
      (sent : ((bus, i :: core), (1 : F)) ∈ events) : Backed log valid core := by
    obtain ⟨route, air, r, out, member, provider⟩ :=
      provider_of_request check.decoded inventory eval balanced external kind sent
    exact ⟨_, provider.core_hash setup logged, rows imports exports heights traces events boundary
      eval balanced external logged prior route air r out bus i core member provider⟩
  rcases request with ⟨slot, sent⟩ | ⟨index, sent⟩
  · exact serve 45 slot (.inl rfl) sent
  · exact serve 120 index (.inr rfl) sent

end VLean.K
