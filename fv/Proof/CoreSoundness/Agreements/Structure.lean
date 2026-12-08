/- Read the eta flag of an installed structure. -/
import Proof.CoreSoundness.Agreements.Projection
import Spec.Rules.StructureRows

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core VLean.Core.StructureRows

structure StructureAgreement (ds : ProjectionRows.Declarations) (names : Names)
    (env : ConLeche.Env) : Prop where
  -- IndData with one constructor, no indices and recursion flag zero enables structure eta.
  etaFlag : ∀ c np, ds.indData c np 0 1 0 → ∀ cv caps,
    env.find? (names.constant c) = some (.indInfo cv caps) → caps.eta = true

end VLean.CoreSoundness
