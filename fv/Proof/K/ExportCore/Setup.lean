import Proof.K.ExportCore.Routing

/-! The dynamic CORE rows start from the header computed in setup.
The quotient rows use four completed CORE digests produced in setup. -/

set_option autoImplicit false
namespace VLean.K.ExportCore
open Swirl J0

def paramDigest (params : Array F) (start : Nat) : Digest :=
  (List.range 8).map (fun i => cell params (start + 2 * i))

/-- The setup transcript entries needed by the export providers. The quotient
provider's address and info occupy the two digest slots preceding its CORE. -/
structure SetupLogged (params : Array F) (log : Log) : Prop where
  header : (⟨zero, J0.header 81, paramDigest params 384⟩ : Call) ∈ log
  negative : ∀ i < 8, cell params (385 + 2 * i) = -cell params (384 + 2 * i)
  quotient : ∀ coreSlot ∈ [1744, 1824, 1904, 1984],
    ∃ addressed informed : Digest,
      (⟨paramDigest params 384, paramDigest params (coreSlot - 32), addressed⟩ : Call) ∈ log ∧
      (⟨addressed, paramDigest params (coreSlot - 16), informed⟩ : Call) ∈ log ∧
      (⟨informed, paramDigest params 352, paramDigest params coreSlot⟩ : Call) ∈ log

end VLean.K.ExportCore
