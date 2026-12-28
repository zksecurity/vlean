import Spec.CoreSoundness.Translation
import ConLeche.Kernel.Inductives.RecCheck

set_option autoImplicit false
namespace VLean.K.Nested.Apps

/-- K17 on the VLean expression type. A free-variable annotation is retained
verbatim on a miss, and a replacement image is inserted verbatim on a hit. -/
def replaceFVars (f : Nat → Option VLean.Expr) : VLean.Expr → VLean.Expr
  | e@(.fvar i _) => (f i).getD e
  | .app a b => .app (replaceFVars f a) (replaceFVars f b)
  | .lam a b => .lam (replaceFVars f a) (replaceFVars f b)
  | .pi a b => .pi (replaceFVars f a) (replaceFVars f b)
  | .letE t v b => .letE (replaceFVars f t) (replaceFVars f v) (replaceFVars f b)
  | .proj c i e => .proj c i (replaceFVars f e)
  | e => e

/-- The sentinel is identified structurally, since several store identifiers
can denote the same bound variable. -/
def withoutSentinel : VLean.Expr → Option VLean.Expr
  | .bvar 0 => none
  | e => some e

theorem withoutSentinel_of_ne {e : VLean.Expr} (h : e ≠ .bvar 0) :
    withoutSentinel e = some e := by
  cases e with
  | bvar i => cases i <;> simp_all [withoutSentinel]
  | _ => rfl

def tableLookup (table : List VLean.Expr) (i : Nat) : Option VLean.Expr :=
  table[i]?.bind withoutSentinel

def erasedFVar (i : Nat) : Option VLean.Expr := some (.fvar i (.sort .zero))

def eraseFVarTys (e : VLean.Expr) : VLean.Expr := replaceFVars erasedFVar e

/-- Slot and level names may be assigned by the caller. The translation
uses the identity for free-variable indices, which are the table keys. -/
theorem term_replaceFVars (names : CoreSoundness.Names) (f : Nat → Option VLean.Expr)
    (e : VLean.Expr) :
    CoreSoundness.term names id (replaceFVars f e) =
      (CoreSoundness.term names id e).replaceFVars
        (fun i => (f i).map (CoreSoundness.term names id)) := by
  induction e with
  | fvar i ty =>
    cases found : f i <;> simp [replaceFVars, CoreSoundness.term, ConLeche.Expr.replaceFVars, found]
  | _ => simp_all [replaceFVars, CoreSoundness.term, ConLeche.Expr.replaceFVars]

theorem term_eraseFVarTys (names : CoreSoundness.Names) (e : VLean.Expr) :
    CoreSoundness.term names id (eraseFVarTys e) =
      (CoreSoundness.term names id e).eraseFVarTys := by
  rw [eraseFVarTys, term_replaceFVars]
  rfl

end VLean.K.Nested.Apps
