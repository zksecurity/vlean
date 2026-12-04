import Spec.DefEqInclusion.Rules
import Spec.DefEqInclusion.Translation

set_option autoImplicit false

namespace VLean.Inclusion

structure Buses where
  env : ConstEnv
  red : Expr → Expr → Prop
  infer : Expr → Expr → Prop
  fullInfer : Expr → Expr → Prop
  lnorm : Level → Level → Prop
  levelEqArray : List Level → List Level → Prop
  inst : Expr → List Expr → Nat → Expr → Prop
  spine : Expr → Expr → List Expr → Prop
  shape : Expr → Prop
  normal : Expr → Nat → Prop
  natSafe : Expr → Expr → Prop

def Buses.strengthened (p : Buses) : Expr → Expr → Bool → Prop :=
  DefEq p.env p.red p.infer p.fullInfer p.lnorm p.levelEqArray p.inst p.spine p.shape p.normal p.natSafe

def Buses.original (p : Buses) : Expr → Expr → Bool → Prop :=
  VLean.DefEq p.env p.red p.infer p.lnorm p.levelEqArray p.inst p.spine p.shape p.normal p.natSafe

-- A bus may use the available variables in its input, including annotations.
-- In particular, it cannot manufacture a variable that the next binder captures.
def PreservesScope (bus : Expr → Expr → Prop) : Prop :=
  ∀ (available : Nat → Prop) (a b : Expr), bus a b → Scoped available a → Scoped available b

def Transports (names : Names) (bus : Expr → Expr → Prop)
    (target : Nat → ConLeche.Expr → ConLeche.Expr → Prop) : Prop :=
  ∀ (available : Nat → Prop) (index : Nat → Nat) (depth : Nat) (a b : Expr), bus a b →
    Scoped available a → (∀ i, available i → index i < depth) →
    (∀ i j, available i → available j → i < j → index i < index j) →
    target depth (term names index a) (term names index b)

structure Agreement (p : Buses) (names : Names) (env : ConLeche.Env) : Prop where
  reduction : Transports names p.red (ConLeche.Rules.Red env)
  inference : Transports names p.infer (ConLeche.Rules.Infer env .io)
  fullInference : Transports names p.fullInfer (ConLeche.Rules.Infer env .full)
  redScope : PreservesScope p.red
  inferScope : PreservesScope p.infer
  fullScope : PreservesScope p.fullInfer
  sorts : ∀ (u v n : Level), p.lnorm u n → p.lnorm v n →
    ConLeche.Level.isEquiv (level names u) (level names v) = some true
  constants : ∀ (us vs : List Level), p.levelEqArray us vs →
    ConLeche.Level.isEquivList (us.map (level names)) (vs.map (level names)) = some true
  opening : ∀ (r : Nat → Nat) (b x b' : Expr), p.inst b [x] 0 b' →
    term names r b' = (term names r b).instantiate1 (term names r x)
  head : ∀ (r : Nat → Nat) (f h : Expr) (xs : List Expr), p.spine f h xs →
    (term names r f).getAppFn = term names r h

end VLean.Inclusion
