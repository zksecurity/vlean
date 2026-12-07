/- Identify the installed K recursor from the published K facts. -/
import Proof.CoreSoundness.Agreements.Recursor

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

-- RecK at the RecData rank identifies an installed recursor with the K flag.
def RecursorKAgreement (s : Environment) (ds : RecursorRows.Declarations) (n : Names)
    (env : ConLeche.Env) : Prop :=
  ∀ r p i q np, s.recData r p i q → ds.recK r np q → ∀ cv ik rules,
    env.find? (n.constant r) = some (.recInfo cv (p + i) p ik rules) → ik = true

end VLean.CoreSoundness
