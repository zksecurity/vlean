import Spec.CoreSoundness.RecursiveRecursor
import ConLeche.Model.Cover

set_option autoImplicit false

namespace VLean.AdmissionSoundness

/-- State passed between declaration installation steps. The cover accounts for
the inductive fixed-point records used by subsequent family installations.
Agreement is with the source's named publications in this environment. -/
structure ModelledPrefix (V : Type _) [ConLeche.SetTheory V] where
  source : Core.Environment
  declarations : Core.RecursorRows.Declarations
  names : CoreSoundness.Names
  env : ConLeche.Env
  model : ConLeche.Model.EnvModel V env
  cover : ConLeche.Model.LfpCover model []
  agreements : CoreSoundness.Recursive.Agreements source declarations names env

end VLean.AdmissionSoundness
