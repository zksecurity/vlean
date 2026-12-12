/-
Concrete decoded slots for Quot.ind, Quot.mk and Quot. The two offered type
facts have the corresponding positional type templates from vlean-hash/src/quotient.rs.
Written against commit e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845; not re-inspected since.
This environment exercises the quotient reduction rule before admission.
-/
import Proof.CoreLocality.Examples
import Spec.Rules.QuotientRows
set_option autoImplicit false
namespace VLean.Core.Examples

def quotFamily (a r : Expr) : Expr := .app (.app (.const 2 [.param 0]) a) r

def quotCtor (a r x : Expr) : Expr := .app (.app (.app (.const 1 [.param 0]) a) r) x

def quotRelation : Expr := .pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))

def quotSlotType : Nat → Expr
  | 0 => .pi (.sort (.param 0)) (.pi quotRelation
      (.pi (.pi (quotFamily (.bvar 1) (.bvar 0)) (.sort .zero))
        (.pi (.pi (.bvar 2) (.app (.bvar 1) (quotCtor (.bvar 3) (.bvar 2) (.bvar 0))))
          (.pi (quotFamily (.bvar 3) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))
  | 1 => .pi (.sort (.param 0)) (.pi quotRelation (.pi (.bvar 1) (quotFamily (.bvar 2) (.bvar 1))))
  | _ => .sort .zero

def quotEnv : Environment := { natEnv with
  kind := fun c => match c with | 0 => .quotIndSlot | 1 => .quotMkSlot | _ => .other
  natAddress := fun _ => false
  quotAddress := fun c => match c with | 0 => some .ind | 1 => some .mk | _ => none
  slotType := quotSlotType
  constType := fun c ar t p => c < 2 ∧ ar = 1 ∧ t = quotSlotType c ∧ p = 2 }

-- This untyped reduction singles out the fourth eliminator argument and third constructor argument.
def quotMajor : Expr :=
  .app (.app (.app (.const 1 [.zero]) propSort) propSort) typeSort

def quotIndCall : Expr :=
  .app (.app (.app (.app (.app (.const 0 [.zero]) propSort) propSort) propSort) identity) quotMajor

end VLean.Core.Examples
