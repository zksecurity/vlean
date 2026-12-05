import Proof.Families.MutualTreeForestSyntax

set_option autoImplicit false
namespace VLean.Core.Families.Example.TreeForest

/-- The declarations and all three computation rules, with the shared
parameter, two motives, and the member-ordered three minors. -/
theorem canonicalDeclarations :
    let w := Level.param 0
    let v := Level.param 0
    let u := Level.param 1
    let Tw := Expr.const treeMember.former.index [w]
    let Fw := Expr.const forestMember.former.index [w]
    let T := Expr.const treeMember.former.index [u]
    let F := Expr.const forestMember.former.index [u]
    let N := Expr.const nodeCtor.index [u]
    let Z := Expr.const nilCtor.index [u]
    let C := Expr.const consCtor.index [u]
    let RT := Expr.const treeMember.recursor.index [v,u]
    let RF := Expr.const forestMember.recursor.index [v,u]
    let binderTypes := [Expr.sort (.succ u),
      .pi (.app T (.bvar 0)) (.sort v),
      .pi (.app F (.bvar 1)) (.sort v),
      .pi (.bvar 2) (.pi (.app F (.bvar 3)) (.pi (.app (.bvar 2) (.bvar 0))
        (.app (.bvar 4) (apps N [.bvar 5,.bvar 2,.bvar 1])))),
      .app (.bvar 1) (.app Z (.bvar 3)),
      .pi (.app T (.bvar 4)) (.pi (.app F (.bvar 5))
        (.pi (.app (.bvar 5) (.bvar 1)) (.pi (.app (.bvar 5) (.bvar 1))
          (.app (.bvar 6) (apps C [.bvar 8,.bvar 3,.bvar 2])))))]
    let front := [Expr.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
    treeMember.former.type = .pi (.sort (.succ w)) (.sort (.succ w)) ∧
    forestMember.former.type = .pi (.sort (.succ w)) (.sort (.succ w)) ∧
    nodeCtor.type = .pi (.sort (.succ w)) (.pi (.bvar 0) (.pi (.app Fw (.bvar 1)) (.app Tw (.bvar 2)))) ∧
    nilCtor.type = .pi (.sort (.succ w)) (.app Fw (.bvar 0)) ∧
    consCtor.type = .pi (.sort (.succ w)) (.pi (.app Tw (.bvar 0)) (.pi (.app Fw (.bvar 1)) (.app Fw (.bvar 2)))) ∧
    treeMember.recursor.type = binderTypes.foldr Expr.pi (.pi (.app T (.bvar 5)) (.app (.bvar 5) (.bvar 0))) ∧
    forestMember.recursor.type = binderTypes.foldr Expr.pi (.pi (.app F (.bvar 5)) (.app (.bvar 4) (.bvar 0))) ∧
    nodeCtor.rhs = binderTypes.foldr Expr.lam (.lam (.bvar 5) (.lam (.app F (.bvar 6))
      (apps (.bvar 4) [.bvar 1,.bvar 0,apps RF (front ++ [.bvar 0])])) ) ∧
    nilCtor.rhs = binderTypes.foldr Expr.lam (.bvar 1) ∧
    consCtor.rhs = binderTypes.foldr Expr.lam (.lam (.app T (.bvar 5)) (.lam (.app F (.bvar 6))
      (apps (.bvar 2) [.bvar 1,.bvar 0,apps RT (front ++ [.bvar 1]),apps RF (front ++ [.bvar 0])]))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end VLean.Core.Families.Example.TreeForest
