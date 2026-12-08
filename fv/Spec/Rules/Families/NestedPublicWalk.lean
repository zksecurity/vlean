/-
Planned public nested admission: finite views, inert raw terms, the literal
container reading and the field sort check used by the positivity walk in
NestedPublicPositiveWalk.lean. Rust has not implemented this replacement.

Every term here is a con-leche term obtained by `encode`, so a constant is
named by its slot index. Every view is a finite environment rebuilt from
public data (`Sources.environment` plus encoded block entries), never the
environment of a checker run.
-/
import Spec.Rules.Families.NestedSources
import ConLeche.Complete.PosDerivComplete

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-! ## Finite views -/

/-- A block constant as a typed entry of a view. Only its type is read. -/
def typedEntry (ps : List ConLeche.Name) (c : Constant) : ConLeche.ConstantInfo :=
  .thmInfo ⟨indexNames.constant c.index, ps, encode ps c.type⟩

def extendView (view : ConLeche.Env) (ps : List ConLeche.Name) (cs : List Constant) : ConLeche.Env :=
  ⟨view.consts ++ cs.map (typedEntry ps), view.tables⟩

/-! ## Inert raw terms -/

/-- An encoded term whose raw form is inert at the stage. -/
def RawInert (stage : Context) (ps : List ConLeche.Name) (e : ConLeche.Expr) : Prop :=
  ∃ r, encode ps r = e ∧ Inert stage r

/-! ## Container readings (con-leche's `nestInstType`, literally) -/

def InstLit (ctx : ConLeche.NestCtx) (hi : Nat) (key : ConLeche.NestKey) (nI : Nat)
    (cty : ConLeche.Expr) : Prop :=
  ∃ (cvC : ConLeche.ConstantVal) (capsC : ConLeche.IndCaps) (s : ConLeche.Level),
    ctx.find? key.cname = some (.indInfo cvC capsC) ∧ key.lvls.length = cvC.levelParams.length ∧
    ConLeche.formerDefHeaded cvC = false ∧ (cvC.type.stripPis key.ds.length).isSome = true ∧
    ConLeche.instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) = some cty ∧
    cty.piBinders.2 = .sort s ∧
    (cty.piBinders.1.any fun b => b.nestOcc ctx.names ctx.nP hi) = false ∧
    ConLeche.Level.isEquiv s ctx.sort = some true ∧ nI = cty.piBinders.1.length

/-! ## Field sorts -/

def FieldSortOk (isProp large : Bool) (s : ConLeche.Level) (idxArgs : List ConLeche.Expr)
    (fv : ConLeche.Expr) (u : ConLeche.Level) : Prop :=
  (isProp = false → ConLeche.Level.leq u s = some true) ∧
  (isProp = true → large = true → (ConLeche.Level.isEquiv u .zero == some true || idxArgs.contains fv) = true)

end VLean.Core.Families.Nested.PublicCheck
