/-
Planned public nested admission: the generator input over walked data.

`pubGenWithData` computes con-leche's recursor-generator input (`ClassGen`)
from the encoded block, its canonical parameters, the class reading, a
finite view `fe` of the outside families and one walked datum per class and
constructor. A constructor's field kinds are read off the opening of its
walked datum, as the checker's constructor stage reads the first recorded
normal form; its declared telescope is the class's literal specialization.
The two can differ: a recursive field whose specialized type contains a
beta-redex has a reduced walked form. The data are not constrained here; the
certificate relates them to the recorded rows. No checker operation runs.
-/
import Spec.Rules.Families.NestedPublicGenerator

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

/-- A class's constructor with a given walked datum `tyN`: the field kinds read off the datum's
opening at the constructor's unique minor premise, the declared telescope the class's literal
specialization. -/
def pubCtorWith (p : ConLeche.BlockShape) (rd : ConLeche.ClassRead) (M : ConLeche.TargetMajor)
    (c : Nat) (ctor : ConLeche.ConstantVal × Nat) (tyN : ConLeche.Expr) :
    Option ConLeche.ClassCtor := do
  let tyD ← ConLeche.instPisWith M.ds (ConLeche.targetCtorAt M ctor.1)
  let (_, ihs) ← (ConLeche.classMinorSlot (m := Except ConLeche.CheckError) rd c ctor.1.name).toOption
  let (fvs, _) ← ConLeche.openPisAtFvars ctor.2 tyN (p.nP + p.k)
  let kinds ← (ConLeche.classFieldsOf (m := Except ConLeche.CheckError) p ctor.1.name ihs 0 fvs).toOption
  pure ⟨ctor.1, ctor.2, kinds, tyD, tyN⟩

/-- Every class's constructors over the walked data, one datum per constructor, in class order. -/
def pubCtorsWith (p : ConLeche.BlockShape) (rd : ConLeche.ClassRead)
    (Ms : List ConLeche.TargetMajor) (data : List (List ConLeche.Expr)) :
    Option (List (List ConLeche.ClassCtor)) :=
  (List.range Ms.length).mapM fun c => do
    let M := Ms.getD c default
    let ds := data.getD c []
    if ds.length = M.ctors.length then
      (M.ctors.zip ds).mapM fun q => pubCtorWith p rd M c q.1 q.2
    else none

/-- **The generator input over walked data**, a function of the encoded block, its canonical
parameters, the outside view, the class reading and the data matrix. -/
def pubGenWithData (fe : ConLeche.FEnv) (p : ConLeche.BlockShape) (params : List ConLeche.Expr)
    (rd : ConLeche.ClassRead) (data : List (List ConLeche.Expr)) : Option ConLeche.ClassGen := do
  let Ms ← pubMajors fe p params rd
  let ctors ← pubCtorsWith p rd Ms data
  let formerTys ← Ms.mapM (pubFormerTy fe p)
  let g0 : ConLeche.ClassGen := ⟨p.nP, params, Ms, formerTys, rd.slots, ctors,
    ConLeche.structElimLevel p.elim p.large, []⟩
  let pre ← g0.prefixBinders
  pure { g0 with pre := pre }

end VLean.Core.Families.Nested.PublicCheck
