import Spec.CoreSoundness.Recursor

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

-- RecK at the RecData rank identifies an installed recursor with the K flag.
def RecursorKAgreement (s : Environment) (ds : RecursorRows.Declarations) (n : Names)
    (env : ConLeche.Env) : Prop :=
  ∀ r p i q np, s.recData r p i q → ds.recK r np q → ∀ cv ik rules,
    env.find? (n.constant r) = some (.recInfo cv (p + i) p ik rules) → ik = true

inductive IotaKReduction (s : Environment) (ds : RecursorRows.Declarations) : Expr → Expr → Prop where
  | red_iota_k (e out : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (pub : RecursorRows.Public s ds w) (ctor : RecursorRows.CtorSpine w)
      (recK : ds.recK w.recSlot (w.ctorPrefix ++ w.fields).length w.provider) (first : w.item = 0)
      (ty family : Expr) (c : Nat) (is : List Expr) (type : Infer s w.major ty)
      (step : ty = family ∨ Red s ty family) (eq : w.major ≠ w.reduced → DefEq s w.major w.reduced true)
      (ind : ds.isInd c = true) (ord : ds.ctorOf w.ctorSlot c 0)
      (head : Spine family (.const c w.ctorLevels) ((w.ctorPrefix ++ w.fields) ++ is))
      (indices : is.length = w.indices.length) (noFields : w.fields.length = 0)
      (fire : RecursorRows.Fire ds w out)
      -- added: the constructor prefix contains exactly its parameters.
      (q : Nat) (data : ds.ctorData w.ctorSlot w.ctorPrefix.length w.fields.length q)
      -- added: the stored recursor type has binders through the major position.
      (rt rest : Expr) (decl : s.constType w.recSlot w.levels.length rt w.provider)
      (tele : PiTail rt (w.prefix.length + w.indices.length + 1) rest)
      -- added: certify that the inferred type of the original major inhabits Prop.
      (sort : Expr) (inferProp : Infer s ty sort) (prop : ∃ l, (sort = .sort l ∨ Red s sort (.sort l)) ∧ l.isZero = true)
      (closed : closedPair e out) : IotaKReduction s ds e out

end VLean.CoreSoundness
