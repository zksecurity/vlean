/-
Expression, level and array payloads and their store attributes.
Rust: store.rs expression_air, composite, level_air, array_air, slot_air and
nat_primitive_class; literal.rs literal_hash, literal_chunk and digits;
crates/vlean-cert/src/lib.rs ExprNode, LevelNode and ArrayNode.
Inspected at commit e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.
Assume validated store rows and range-checked indices. Distinct identifiers can
decode to the same payload. Slot indices retain their identity. Natural literals
decode from canonical 24-bit limbs and strings from Unicode scalars. A term alone
does not certify store membership, projection ownership or annotation scope.
This file supplies types and observations for soundness and the auxiliary results.
It defines no catalog judgment.
-/

set_option autoImplicit false

namespace VLean

inductive Level where
  -- store.rs level_air: ZERO
  | zero
  -- store.rs level_air: PARAM
  | param (index : Nat)
  -- store.rs level_air: SUCC
  | succ (level : Level)
  -- store.rs level_air: MAX
  | max (left right : Level)
  -- store.rs level_air: IMAX
  | imax (left right : Level)

def Level.isZero : Level → Bool
  | .zero => true
  | .param _ | .succ _ => false
  | .max u v => u.isZero && v.isZero
  | .imax _ v => v.isZero

inductive Expr where
  -- store.rs expression_air: BVAR
  | bvar (index : Nat)
  -- store.rs expression_air: FVAR
  | fvar (level : Nat) (type : Expr)
  -- store.rs expression_air: SORT
  | sort (level : Level)
  -- store.rs expression_air: CONST
  | const (slot : Nat) (levels : List Level)
  -- store.rs expression_air: APP
  | app (function argument : Expr)
  -- store.rs expression_air: LAM
  | lam (domain body : Expr)
  -- store.rs expression_air: PI
  | pi (domain body : Expr)
  -- store.rs expression_air: LET
  | letE (type value body : Expr)
  -- store.rs expression_air: PROJ
  | proj (owner index : Nat) (target : Expr)
  -- store.rs expression_air: NAT; literal.rs digits
  | natLit (value : Nat)
  -- store.rs expression_air: STR; literal.rs digits
  | strLit (value : String)

def Expr.lbr : Expr → Nat
  | .bvar i => i + 1
  | .fvar .. | .sort _ | .const .. | .natLit _ | .strLit _ => 0
  | .app f x => max f.lbr x.lbr
  | .lam a b | .pi a b => max a.lbr (b.lbr - 1)
  | .letE t v b => max t.lbr (max v.lbr (b.lbr - 1))
  | .proj _ _ t => t.lbr

def Expr.fvb : Expr → Nat
  | .fvar d _ => d + 1
  | .bvar _ | .sort _ | .const .. | .natLit _ | .strLit _ => 0
  | .app a b | .lam a b | .pi a b => max a.fvb b.fvb
  | .letE t v b => max t.fvb (max v.fvb b.fvb)
  | .proj _ _ t => t.fvb

-- Projections of Slot.kind and the NatOp class for the same validated slot.
-- nat_primitive_class assigns 0 or the pinned address's class in 1 through 15.
-- ConstEnv exposes these observations; store validation is assumed above.
structure ConstEnv where
  isDefOrThm : Nat → Bool
  natOpClass : Nat → Nat

namespace Core

-- store.rs expression_air, FVAR arm: the type has no loose bound variables
-- (a.lbr = 0) and all its free variables precede this index (a.fvb ≤ i).
-- Annotations themselves are validated expression rows, recursively.
def StoreScoped (available : Nat → Prop) : Expr → Prop
  | .fvar i t => available i ∧ t.lbr = 0 ∧ t.fvb ≤ i ∧ StoreScoped available t
  | .app f x | .lam f x | .pi f x => StoreScoped available f ∧ StoreScoped available x
  | .letE t v b => StoreScoped available t ∧ StoreScoped available v ∧ StoreScoped available b
  | .proj _ _ t => StoreScoped available t
  | _ => True

end Core

end VLean
