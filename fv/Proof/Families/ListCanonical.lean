import Proof.Families.ListExample

set_option autoImplicit false
namespace VLean.Core.Families.Example.ListFamily
open CoreSoundness

/-- The selected polymorphic certificate has List's parameter, motive,
minor and recursive-call binder order. -/
theorem canonicalDeclarations :
    let u := ConLeche.Level.param ConLeche.uN
    let v := ConLeche.Level.param ConLeche.u1N
    let A := ConLeche.Expr.sort (.succ u)
    let L := ConLeche.Expr.const ConLeche.listName [u]
    let N := ConLeche.Expr.const ConLeche.listNilName [u]
    let C := ConLeche.Expr.const ConLeche.listConsName [u]
    let R := ConLeche.Expr.const (ConLeche.listName.str "rec") [v,u]
    let motive := ConLeche.Expr.forallE (.app L (.bvar 0)) (.sort v)
    let nilMinor := ConLeche.Expr.app (.bvar 0) (.app N (.bvar 1))
    let consMinor := ConLeche.Expr.forallE (.bvar 2) (.forallE (.app L (.bvar 3))
      (.forallE (.app (.bvar 3) (.bvar 0))
        (.app (.bvar 4) (ConLeche.Expr.mkAppN C [.bvar 5,.bvar 2,.bvar 1]))))
    let binders := [A,motive,nilMinor,consMinor]
    term (declarationNames names [ConLeche.uN]) id formerType = .forallE A A ∧
    term (declarationNames names [ConLeche.uN]) id nilDeclType = .forallE A (.app L (.bvar 0)) ∧
    term (declarationNames names [ConLeche.uN]) id consDeclType = .forallE A
      (.forallE (.bvar 0) (.forallE (.app L (.bvar 1)) (.app L (.bvar 2)))) ∧
    term (declarationNames names [ConLeche.u1N,ConLeche.uN]) id recursorType =
      binders.foldr ConLeche.Expr.forallE (.forallE (.app L (.bvar 3)) (.app (.bvar 3) (.bvar 0))) ∧
    term (declarationNames names [ConLeche.u1N,ConLeche.uN]) id nilBody =
      binders.foldr ConLeche.Expr.lam (.bvar 1) ∧
    term (declarationNames names [ConLeche.u1N,ConLeche.uN]) id consBody =
      binders.foldr ConLeche.Expr.lam (.lam (.bvar 3) (.lam (.app L (.bvar 4))
        (ConLeche.Expr.mkAppN (.bvar 2) [.bvar 1,.bvar 0,
          ConLeche.Expr.mkAppN R [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 0]]))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end VLean.Core.Families.Example.ListFamily
