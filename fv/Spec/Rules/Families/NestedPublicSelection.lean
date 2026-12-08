/-
Class-row selection for the planned public nested rule. Rust still checks
the private mutual block. Every row for a class's constructor is either
a positive literal key match or a positive rigid apartness derivation.
Only matching rows must agree with that class's walked constructor datum.
-/
import Spec.Rules.Families.NestedPublicApartness
import Spec.Rules.Families.NestedPublicWalkedGenerator

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

inductive ParamApartAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (absM : ConLeche.Expr → ConLeche.Expr) (pfvs : List ConLeche.Expr) (d : Nat) :
    ConLeche.Expr → ConLeche.Expr → Prop where
  | open_ {a b : ConLeche.Expr}
      (scope : (a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ pfvs.length) &&
        decide (b.fvarB ≤ pfvs.length)) = false) : ParamApartAt source stage ps view absM pfvs d a b
  | rigid {a b : ConLeche.Expr}
      (leftBound : a.bvarB = 0) (rightBound : b.bvarB = 0)
      (leftFree : a.fvarB ≤ pfvs.length) (rightFree : b.fvarB ≤ pfvs.length)
      (apart : ApartAt source stage ps view d
        (absM (ConLeche.targetCanonParams pfvs a)) (absM (ConLeche.targetCanonParams pfvs b))) :
      ParamApartAt source stage ps view absM pfvs d a b

inductive ParamsApartAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (absM : ConLeche.Expr → ConLeche.Expr) (pfvs : List ConLeche.Expr) (d : Nat) :
    List ConLeche.Expr → List ConLeche.Expr → Prop where
  | here {a b : ConLeche.Expr} {as bs : List ConLeche.Expr}
      (apart : ParamApartAt source stage ps view absM pfvs d a b) :
      ParamsApartAt source stage ps view absM pfvs d (a :: as) (b :: bs)
  | skip {a b : ConLeche.Expr} {as bs : List ConLeche.Expr}
      (same : ParamPairLit view absM pfvs a b)
      (rest : ParamsApartAt source stage ps view absM pfvs d as bs) :
      ParamsApartAt source stage ps view absM pfvs d (a :: as) (b :: bs)
  | shortL {b : ConLeche.Expr} {bs : List ConLeche.Expr} :
      ParamsApartAt source stage ps view absM pfvs d [] (b :: bs)
  | shortR {a : ConLeche.Expr} {as : List ConLeche.Expr} :
      ParamsApartAt source stage ps view absM pfvs d (a :: as) []

def KeyApartAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (p : ConLeche.BlockShape) (formerTys : List ConLeche.Expr)
    (M : ConLeche.TargetMajor) (us : List ConLeche.Level) (ds : List ConLeche.Expr) : Prop :=
  (ConLeche.Level.isEquivList M.lvls us == some true) = false ∨
    (ConLeche.Level.isEquivList M.lvls us = some true ∧
      ParamsApartAt source stage ps view
        (ConLeche.targetAbs p.memberNames (p.lps.map .param)
          (ConLeche.targetHoles formerTys M.pfvs.length))
        M.pfvs (M.pfvs.length + formerTys.length) M.ds ds)

/-- A row agrees with the walked datum `T`, independently of the declared specialization. -/
structure RowRefAt (p : ConLeche.BlockShape) (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead)
    (c : Nat) (x : ConLeche.ClassCtor) (T : ConLeche.Expr) (e : ConLeche.NestCtorNf) : Prop where
  ctor : e.ctor = x.cv.name
  tele : teleRelB (specsOf g x) T.eraseFVarTys e.ty.eraseFVarTys = true
  kinds : ∀ s ihs, ConLeche.classMinorSlot (m := ConLeche.CheckM) rd c x.cv.name = .ok (s, ihs) →
    ∃ fvs r, ConLeche.openPisAtFvars x.nF e.ty (p.nP + p.k) = some (fvs, r) ∧
      ConLeche.classFieldsOf (m := ConLeche.CheckM) p x.cv.name ihs 0 fvs = .ok x.kinds
  leaf : ∀ (i t tele : Nat), x.kinds.getD i .ordinary = .recursive t tele →
    ∃ bs l us, canonLeaf (p.nP + p.k) x.nF e.ty i tele = some (bs, l) ∧
      l.getAppFn = .const (g.cls.getD t default).ind us ∧
      (ConLeche.Expr.mkAppN (.const (g.cls.getD t default).ind us)
        (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc p.memberNames 0 0 = true

def RowSelectAt (source : Environment) (stage : Context) (ps : List ConLeche.Name)
    (view : ConLeche.Env) (p : ConLeche.BlockShape) (g : ConLeche.ClassGen)
    (rd : ConLeche.ClassRead) (Ms : List ConLeche.TargetMajor) (e : ConLeche.NestCtorNf) : Prop :=
  (∀ M ∈ Ms, M.ctors.any (·.1.name == e.ctor) = true →
    KeyMatch view p (p.formers.map (·.type)) M e.lvls e.ds ∨
      KeyApartAt source stage ps view p (p.formers.map (·.type)) M e.lvls e.ds) ∧
  ∀ (c : Nat) (x : ConLeche.ClassCtor), x ∈ g.ctors.getD c [] → e.ctor = x.cv.name →
    KeyMatch view p (p.formers.map (·.type)) (Ms.getD c default) e.lvls e.ds →
      RowRefAt p g rd c x x.tyN e ∧ RowMatch view p (p.formers.map (·.type)) g x e

end VLean.Core.Families.Nested.PublicCheck
