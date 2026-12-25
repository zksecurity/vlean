import Spec.Rules.Families.NestedPublicRelaxedCertificate

/-! Locality for the positional expressions used in a public nested
certificate. Unlike the published syntax, a term being opened can also
have dependencies in a free variable's type. The two literal names stand
for implicit dependencies. Slot names are numeric, so they are distinct. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck

def Fits (Q : ConLeche.Name → Prop) : ConLeche.Expr → Prop
  | .const c _ => Q c
  | .lit (.natVal _) => Q ConLeche.natName
  | .lit (.strVal _) => Q ConLeche.stringName
  | .fvar _ t | .proj _ _ t => Fits Q t
  | .app a b | .lam a b | .forallE a b => Fits Q a ∧ Fits Q b
  | .letE t v b => Fits Q t ∧ Fits Q v ∧ Fits Q b
  | .bvar _ | .sort _ => True

/-- Only observations made by the two forms of inert heads. -/
structure StageMoves (Q : ConLeche.Name → Prop) (Γ Δ : Context) : Prop where
  type : ∀ i u t q, Q (indexNames.constant i) → Γ.1.constType i u t q → Δ.1.constType i u t q
  columns : ∀ i u t q, Q (indexNames.constant i) → Γ.1.constType i u t q →
    Δ.2.isInd i = Γ.2.isInd i ∧ Δ.1.kind i = Γ.1.kind i ∧
    Δ.1.eliminator i = Γ.1.eliminator i ∧ Δ.1.natOpClass i = Γ.1.natOpClass i

/-- The selected lookups agree, and the types and values they yield
can be used in further lookups. -/
structure ViewMoves (Q : ConLeche.Name → Prop) (v v' : ConLeche.Env) : Prop where
  find : ∀ c, Q c → v'.find? c = v.find? c
  type : ∀ c ci, Q c → v.find? c = some ci → Fits Q ci.toConstantVal.type
  value : ∀ c cv e hint, Q c → v.find? c = some (.defnInfo cv e hint) → Fits Q e

/-- A literal of a retained kind still reads the same type slot. -/
structure LiteralMoves (Q : ConLeche.Name → Prop) (s s' : Environment) : Prop where
  nat : ∀ i t q, Q ConLeche.natName → s.natAddress i = true → s.constType i 0 t q →
    NatSlots s → Q (indexNames.constant i) ∧ s'.natAddress i = true ∧
      s'.constType i 0 t q ∧ NatSlots s'
  string : ∀ i t q, Q ConLeche.stringName → s.stringAddress i = some .stringType →
    s.constType i 0 t q → StringSlots s → Q (indexNames.constant i) ∧
      s'.stringAddress i = some .stringType ∧ s'.constType i 0 t q ∧ StringSlots s'

end VLean.EndToEnd.Selection.Nested
