import Spec.CoreSoundness.Rules
import Spec.CoreSoundness.Translation
import ConLeche.Model.Rules.Motive

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core

-- A declaration's indices refer to its own formal universe parameters.
def declarationNames (names : Names) (params : List ConLeche.Name) : Names :=
  { names with levelParam := fun i => params[i]?.getD .anonymous }

-- Names at the pinned string and list addresses used by rule/string.rs.
def stringName : StringPin → ConLeche.Name
  | .stringType => ConLeche.stringName
  | .ofList => ConLeche.stringOfListName
  | .listCons => ConLeche.listConsName
  | .listNil => ConLeche.listNilName
  | .charType => ConLeche.charName
  | .charOfNat => ConLeche.charOfNatName

-- Slot classification from store.rs nat_primitive_class and the order of the
-- fourteen binary addresses in reserved.rs. Agreement queries only classes 1–14.
def primitiveName : Nat → ConLeche.Name
  | 1 => ConLeche.natAddName
  | 2 => ConLeche.natSubName
  | 3 => ConLeche.natMulName
  | 4 => ConLeche.natDivName
  | 5 => ConLeche.natModName
  | 6 => ConLeche.natGcdName
  | 7 => ConLeche.natPowName
  | 8 => ConLeche.natBeqName
  | 9 => ConLeche.natBleName
  | 10 => ConLeche.natLandName
  | 11 => ConLeche.natLorName
  | 12 => ConLeche.natXorName
  | 13 => ConLeche.natShiftLeftName
  | 14 => ConLeche.natShiftRightName
  | _ => .anonymous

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
  -- Packing at successor also uses the stored Nat, zero and successor declarations.
  natCtorLookup : ∀ (c provider : Nat) (t : Expr) (succ : Bool), source.natCtorAddress c = some succ →
    source.constType c 0 t provider →
    names.constant c = (if succ then ConLeche.natSuccName else ConLeche.natZeroName) ∧
      (succ = true → ConLeche.natLitStored env = true)
  -- Each eligible string-package lookup fixes its model name. Literal typing
  -- at String also needs the Nat and string-support declarations to be stored.
  stringLookup : ∀ (c provider : Nat) (t : Expr), source.stringAddress c = some .stringType →
    source.constType c 0 t provider → names.constant c = ConLeche.stringName ∧
      ConLeche.strLitStored env = true
  stringHead : ∀ (c arity provider : Nat) (pin : StringPin), stringConstant source c pin arity provider →
    names.constant c = stringName pin
  -- A type fact at Nat's pinned address identifies the model name and the
  -- installed Nat, zero and successor declarations used by literal typing.
  natLookup : ∀ (c provider : Nat) (t : Expr), source.natAddress c = true →
    source.constType c 0 t provider → names.constant c = ConLeche.natName ∧
      ConLeche.natLitStored env = true
  typeLookup : ∀ (c n provider : Nat) (t : Expr), source.constType c n t provider →
    ∃ ci, env.find? (names.constant c) = some ci ∧ ci.toConstantVal.levelParams.length = n ∧
      ci.toConstantVal.levelParams.Nodup ∧
      ci.toConstantVal.type = term (declarationNames names ci.toConstantVal.levelParams) id t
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
