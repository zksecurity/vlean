/-
A universe-zero Quot.lift call for rule/quotient.rs Rule::quotient_reduction(true).
Written against commit e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845; not re-inspected since.
Only slots 0 (Quot.lift) and 1 (Quot.mk) provide types. The translation maps
slot 2 to Quot and every slot from 3 onward to Eq. The templates use slot 3 for Eq.
In the source context P : Prop, p : P, the representative is Prop itself.
-/
import Proof.CoreSoundness.WitnessData.Quotient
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

-- The same call with the in-scope proof p : P as its representative.
def checkedCall : Expr :=
  [carrier, relation, propSort, fn, proofArg,
    [carrier, relation, proofArg].foldl Expr.app (.const 1 [.zero])].foldl Expr.app
    (.const 0 [.zero, .succ .zero])

-- A local proof that the constant function respects the relation, used in a typed call.
def respects : Expr :=
  .fvar 2 (.pi carrier (.pi carrier (.pi (.app (.app relation (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.const 3 [.succ .zero]) propSort) carrier) carrier))))

def typedCall : Expr :=
  [carrier,relation,propSort,fn,respects,
    [carrier,relation,proofArg].foldl Expr.app (.const 1 [.zero])].foldl Expr.app
    (.const 0 [.zero,.succ .zero])

-- Run the original representative at positive first universe.
def positiveCall : Expr :=
  [carrier, relation, propSort, fn, proofArg,
    [carrier, relation, propSort].foldl Expr.app (.const 1 [.succ .zero])].foldl Expr.app
    (.const 0 [.succ .zero, .succ .zero])

end VLean.Core.Examples.Lift
