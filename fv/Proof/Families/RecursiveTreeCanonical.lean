import Proof.Families.RecursiveTreeHistoryExample

set_option autoImplicit false
namespace VLean.Core.Families.Example.FunctionTreeAfter

/-- The function-field equation abstracts its recursive call over the
function argument, using the same hypothesis domain in the checked minor. -/
theorem canonicalDeclarations :
    let D := Expr.const Enumeration.member.former.index []
    let T := Expr.const member.former.index []
    let N := Expr.const ctor.index []
    let R := Expr.const member.recursor.index [.param 0]
    let motiveTy := Expr.pi T (.sort (.param 0))
    let minorTy := Expr.pi (.pi D T) (.pi D
      (.pi (.pi D (.app (.bvar 3) (.app (.bvar 2) (.bvar 0))))
        (.app (.bvar 3) (apps N [.bvar 2,.bvar 1]))))
    member.former.type = .sort (.succ .zero) ∧
    member.recursor.type = .pi motiveTy (.pi minorTy (.pi T (.app (.bvar 2) (.bvar 0)))) ∧
    ctor.rhs = .lam motiveTy (.lam minorTy (.lam (.pi D T) (.lam D
      (apps (.bvar 2) [.bvar 1,.bvar 0,.lam D (apps R [.bvar 4,.bvar 3,.app (.bvar 2) (.bvar 0)])])))) :=
  ⟨rfl,rfl,rfl⟩

end VLean.Core.Families.Example.FunctionTreeAfter
