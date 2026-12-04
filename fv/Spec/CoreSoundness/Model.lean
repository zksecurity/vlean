import Spec.CoreSoundness.Rules
import Spec.DefEqInclusion.Translation
import ConLeche.Model.Rules.Motive

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core VLean.Inclusion

-- A declaration's indices refer to its own formal universe parameters.
def declarationNames (names : Names) (params : List ConLeche.Name) : Names :=
  { names with levelParam := fun i => params[i]?.getD .anonymous }

-- A type fact supplies a declaration with the stated arity, distinct formal parameters and type template.
-- A value fact paired with its type provider supplies that definition's body.
-- The other slot observations occur only in guards of the retained fragment.
structure EnvironmentAgreement (source : Environment) (names : Names) (env : ConLeche.Env) : Prop where
  typeLookup : ∀ (c n provider : Nat) (t : Expr), source.constType c n t provider →
    ∃ ci, env.find? (names.constant c) = some ci ∧ ci.toConstantVal.levelParams.length = n ∧
      ci.toConstantVal.levelParams.Nodup ∧
      ci.toConstantVal.type = term (declarationNames names ci.toConstantVal.levelParams) id t
  definitionLookup : ∀ (c n provider : Nat) (t v : Expr), source.constType c n t provider →
    source.constValue c v provider → source.natOpClass c = 0 → source.eliminator c = false →
    ∃ cv hint, env.find? (names.constant c) = some (.defnInfo cv
      (term (declarationNames names cv.levelParams) id v) hint)

-- The map preserves dependencies of annotations on the available indices.
structure Reindexing where
  available : Nat → Prop
  index : Nat → Nat
  depth : Nat
  below : ∀ i, available i → index i < depth
  ordered : ∀ i j, available i → available j → i < j → index i < index j

def Claims (V : Type _) [ConLeche.SetTheory V] (source : Environment) (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (r : Reindexing) : Prop :=
  let tr := term names r.index
  (∀ a b, Red source a b → Scoped r.available a →
    ConLeche.Model.Rules.RedSem m.M φ r.depth (tr a) (tr b)) ∧
  (∀ a b mode, DefEq source a b mode → Scoped r.available a → Scoped r.available b →
    ConLeche.Model.Rules.DefEqSem m.M φ r.depth (tr a) (tr b)) ∧
  (∀ a t, Check source a t → Scoped r.available a →
    ConLeche.Model.Rules.InferSemFull m.M φ r.depth (tr a) (tr t)) ∧
  (∀ a t, Infer source a t → Scoped r.available a →
    ConLeche.Model.Rules.InferSemIO m.M φ r.depth (tr a) (tr t))

end VLean.CoreSoundness
