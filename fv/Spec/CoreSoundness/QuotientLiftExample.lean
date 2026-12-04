/-
A universe-zero Quot.lift call for the untyped quotient reduction row inspected
in rule/quotient.rs at 389aed5b. Slots 0, 1 and 2 name Quot.lift, Quot.mk and Quot.
The remaining slots map to Eq.
The first two have type facts with the positional templates of the pinned basis.
In the source context P : Prop, p : P, the representative is Prop itself.
-/
import Spec.CoreExamples.QuotientExamples
import Spec.CoreSoundness.Translation
import ConLeche.Kernel.Basis.Names
set_option autoImplicit false
namespace VLean.Core.Examples.Lift
open VLean.CoreSoundness

def names : Names :=
  ⟨fun c => match c with
    | 0 => ConLeche.quotLiftName
    | 1 => ConLeche.quotMkName
    | 2 => ConLeche.quotName
    | _ => ConLeche.eqName, fun i => .num .anonymous i⟩

def coherenceType : Expr :=
  .pi (.bvar 3) (.pi (.bvar 4) (.pi (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.const 3 [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
      (.app (.bvar 3) (.bvar 1)))))

def liftType : Expr :=
  .pi (.sort (.param 0)) (.pi quotRelation (.pi (.sort (.param 1))
    (.pi (.pi (.bvar 2) (.bvar 1)) (.pi coherenceType
      (.pi (quotFamily (.bvar 4) (.bvar 3)) (.bvar 3))))))

def source : Environment := { quotEnv with
  kind := fun c => if c = 0 then .quotLiftSlot else quotEnv.kind c
  quotAddress := fun c => if c = 0 then some .lift else quotEnv.quotAddress c
  slotType := fun c => if c = 0 then liftType else quotSlotType c
  constType := fun c ar t p =>
    (c = 0 ∧ ar = 2 ∧ t = liftType ∧ p = 2) ∨ (c = 1 ∧ ar = 1 ∧ t = quotSlotType 1 ∧ p = 2) }

def carrier : Expr := .fvar 0 propSort
def relation : Expr := .lam carrier (.lam carrier carrier)
def fn : Expr := .lam carrier carrier
def proofArg : Expr := .fvar 1 carrier
def major : Expr := [carrier, relation, propSort].foldl Expr.app (.const 1 [.zero])
def call : Expr :=
  [carrier, relation, propSort, fn, proofArg, major].foldl Expr.app (.const 0 [.zero, .succ .zero])
def reduct : Expr := .app fn propSort

end VLean.Core.Examples.Lift
