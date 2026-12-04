import Spec.CoreSoundness.RecursiveRecursor
import ConLeche.Model.Cover

set_option autoImplicit false

namespace VLean.AdmissionSoundness

/-- Owners of all ranked publications belong to the prefix. The two
slot identifiers in a constructor link or a recursor item are both owners.
Total observations such as slot kind and universe count are store columns. -/
structure PublicationScope (source : Core.Environment) (ds : Core.RecursorRows.Declarations)
    (present : Nat → Prop) : Prop where
  constType : ∀ c n t r, source.constType c n t r → present c
  constValue : ∀ c v r, source.constValue c v r → present c
  recData : ∀ c p i r, source.recData c p i r → present c
  ctorOf : ∀ k c j, ds.ctorOf k c j → present k ∧ present c
  indData : ∀ c p i n f, ds.indData c p i n f → present c
  ctorData : ∀ k p n r, ds.ctorData k p n r → present k
  recK : ∀ c n r, ds.recK c n r → present c
  recItem : ∀ c j n k rhs, ds.recItem c j n k rhs → present c ∧ present k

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
  scope : PublicationScope source declarations fun c => (env.find? (names.constant c)).isSome = true

end VLean.AdmissionSoundness
