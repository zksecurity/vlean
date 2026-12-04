/-
Term and level payloads and the store observations used by definitional equality.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c:
  crates/vlean-circuit/src/store.rs: expression_air, composite, level_air, array_air,
    slot_air, nat_primitive_class
  crates/vlean-circuit/src/literal.rs: literal_hash, literal_chunk, digits
  crates/vlean-cert/src/lib.rs: ExprNode, LevelNode, ArrayNode

Assume a validated store. Distinct identifiers may denote the same expression,
level or array. Each retained rule includes its circuit derivations on decoded terms.
Slot numbers retain their identity. Nat indices denote the store's range-checked
naturals. Expr describes node payloads; its type alone does not certify store
membership, widths, the inductive owner of a projection, or the scope of an
fvar's type. The scope attributes below are those of valid rows.
Literal values decode the base-2^24 digits and Unicode scalars respectively.
Assume canonical natural digits: count is nonzero exactly for a positive value.
A rule that tests count in the expression row need not itself open the digest.
Derivations are finite, so ranks are dropped. Link by inspection only;
there is currently no CI check of correspondence with Rust.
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

end VLean
