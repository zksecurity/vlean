import Spec.Rules.Families.NestedPublicSites

/-!
The literal-discovery gate rejects a container hidden by beta, let or a
definition. These are component controls; they do not assert admission of
the toy environment. Kernel parity is exercised separately by the direct
kernel tests in experiments/nested-class-agreement/KernelHeadControls.lean.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedDiscoveryControls
open ConLeche VLean.Core.Families.Nested.PublicCheck

def familyName : Name := .str .anonymous "ControlList"
def aliasName : Name := .str .anonymous "ControlContainer"
def memberName : Name := .str .anonymous "ControlTree"
def typeOne : ConLeche.Expr := .sort (.succ .zero)
def hole : ConLeche.Expr := .fvar 0 typeOne
def listBody : ConLeche.Expr := .app (.const familyName []) (.bvar 0)
def ctx : NestCtx :=
  { names := [memberName], lps := [], nP := 0, nIdxs := [0], params := [],
    sort := .succ .zero, formers := [],
    find? := fun name =>
      if name == familyName then
        some (.indInfo ⟨familyName, [], .forallE typeOne typeOne⟩ {})
      else if name == aliasName then
        some (.defnInfo ⟨aliasName, [], .forallE typeOne typeOne⟩ (.lam typeOne listBody) .abbrev)
      else none }

def direct : ConLeche.Expr := .app (.const familyName []) hole
def beta : ConLeche.Expr := .app (.lam typeOne listBody) hole
def zeta : ConLeche.Expr := .letE typeOne hole listBody
def delta : ConLeche.Expr := .app (.const aliasName []) hole
/-- `let T := ControlList hole; T`: the closed container value under the identity `let`. -/
def letIdentity : ConLeche.Expr := .letE typeOne direct (.bvar 0)
/-- The identity `let` over a value that is not a container is not literal. -/
def letIdentityOpaque : ConLeche.Expr := .letE typeOne hole (.bvar 0)

theorem direct_literal : literalSite ctx 4 1 direct = true := by decide

theorem beta_hidden (fuel depth : Nat) : literalSite ctx fuel depth beta = false := by
  cases fuel <;> rfl

theorem zeta_hidden (fuel depth : Nat) : literalSite ctx fuel depth zeta = false := by
  cases fuel <;> rfl

theorem delta_hidden (fuel depth : Nat) : literalSite ctx fuel depth delta = false := by
  cases fuel <;> rfl

theorem letIdentity_literal : literalSite ctx 4 1 letIdentity = true := by decide

theorem letIdentityOpaque_hidden (fuel depth : Nat) : literalSite ctx fuel depth letIdentityOpaque = false := by
  cases fuel <;> rfl

end VLean.FamilySoundness.NestedDiscoveryControls
