/- Identify constant lookups and reserved names in the con-leche target. -/
import Spec.Rules.JudgmentRules
import Spec.CoreSoundness.ReservedNames
import Spec.CoreSoundness.Translation
import ConLeche.Model.Rules.Motive

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core

-- A declaration's indices refer to its own formal universe parameters.
def declarationNames (names : Names) (params : List ConLeche.Name) : Names :=
  { names with levelParam := fun i => params[i]?.getD .anonymous }

-- All type providers for a slot must give the arity and translated template of
-- the single declaration returned by find?. Its universe formals are distinct.
-- Independently of the source slot kind, every same-provider type/value pair at
-- class zero with the eliminator off must match a definition at that name.
-- The zero-universe binary primitive fallbacks require the same match independently
-- of the eliminator flag. Hence all such value providers must give the same translated body.
-- The package head lookups below use slotType to select the declaration provider.
-- No additional restriction on slotType is needed.
structure EnvironmentAgreement (source : Environment) (names : Names) (env : ConLeche.Env) : Prop where
  -- Class records identify the authenticated addresses of typed binary operations.
  primitiveLookup : ∀ (c provider : Nat) (t : Expr) (k : Nat), source.natOpClass c = k →
    0 < k → k ≤ 14 → source.constType c 0 t provider → names.constant c = primitiveName k
  -- A typed result slot at either pinned Bool constructor has its corresponding name.
  boolCtorLookup : ∀ (c provider : Nat) (t : Expr) (value : Bool),
    source.boolCtorAddress c = some value → source.constType c 0 t provider →
    names.constant c = (if value then ConLeche.boolTrueName else ConLeche.boolFalseName)
  -- A type provider at a pinned constructor address determines its basis name.
  natCtorLookup : ∀ (c provider : Nat) (t : Expr) (succ : Bool), source.natCtorAddress c = some succ →
    source.constType c 0 t provider →
    names.constant c = (if succ then ConLeche.natSuccName else ConLeche.natZeroName)
  -- Each eligible string-package lookup fixes its model name.
  stringLookup : ∀ (c provider : Nat) (t : Expr), source.stringAddress c = some .stringType →
    source.constType c 0 t provider → names.constant c = ConLeche.stringName
  -- Each typed string-support member resolves to its canonical con-leche name.
  stringHead : ∀ (c arity provider : Nat) (pin : StringPin), stringConstant source c pin arity provider →
    names.constant c = stringName pin
  -- A type fact at the pinned Nat address identifies its name.
  natLookup : ∀ (c provider : Nat) (t : Expr), source.natAddress c = true →
    source.constType c 0 t provider → names.constant c = ConLeche.natName
  -- A source type publication resolves to a stored type with that translated syntax and arity.
  typeLookup : ∀ (c n provider : Nat) (t : Expr), source.constType c n t provider →
    ∃ ci, env.find? (names.constant c) = some ci ∧ ci.toConstantVal.levelParams.length = n ∧
      ci.toConstantVal.levelParams.Nodup ∧
      ci.toConstantVal.type = term (declarationNames names ci.toConstantVal.levelParams) id t
  -- Same-provider type and value facts used for delta match a stored definition.
  definitionLookup : ∀ (c n provider : Nat) (t v : Expr), source.constType c n t provider →
    source.constValue c v provider →
    ((source.natOpClass c = 0 ∧ source.eliminator c = false) ∨
      (n = 0 ∧ 0 < source.natOpClass c ∧ source.natOpClass c ≤ 14)) →
    ∃ cv hint, env.find? (names.constant c) = some (.defnInfo cv
      (term (declarationNames names cv.levelParams) id v) hint)

-- A type fact used at the pinned Quot.ind slot identifies the basis name.
-- A Quot.ind reduction uses this admission fact to identify its eliminator slot.
structure QuotientIndAgreement (source : Environment) (names : Names) : Prop where
  indLookup : ∀ (c p : Nat), source.kind c = .quotIndSlot → source.quotAddress c = some .ind →
    source.constType c 1 (source.slotType c) p → names.constant c = ConLeche.quotIndName

-- The map preserves dependencies of annotations on the available indices.
structure Reindexing where
  available : Nat → Prop
  index : Nat → Nat
  depth : Nat
  below : ∀ i, available i → index i < depth
  ordered : ∀ i j, available i → available j → i < j → index i < index j

end VLean.CoreSoundness
