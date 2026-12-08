import Proof.Families.NestedRoseBase

/-!
# The parameterized nested `Box` block over the actual `UserList` prefix

`Box (α : Type)` with `value : α → Box α` and `node : UserList (Box α) → Box α`, no universe, one parameter,
after the admitted `UserList` family. Slots: former `4`, constructors `5` and `6`, recursor `7`, and the
auxiliary recursor of `UserList (Box α)` `8`. The stored recursor has the parameter, the two motives, then the
`value`, `node`, `nil` and `cons` minors; the terms are generated from the shape.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedBox
open Core Core.Families Core.Families.Nested
open VLean.FamilySoundness.NestedRose (one)

def boxName : ConLeche.Name := .str .anonymous "Box"

def recType : Expr := (.pi (.sort (.succ .zero)) (.pi (.pi (.app (.const 4 []) (.bvar 0)) (.sort (.param 0))) (.pi (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 1))) (.sort (.param 0))) (.pi (.pi (.bvar 2) (.app (.bvar 2) (.app (.app (.const 5 []) (.bvar 3)) (.bvar 0)))) (.pi (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 3))) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 4) (.app (.app (.const 6 []) (.bvar 5)) (.bvar 1))))) (.pi (.app (.bvar 2) (.app (.const 1 [.zero]) (.app (.const 4 []) (.bvar 4)))) (.pi (.pi (.app (.const 4 []) (.bvar 5)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 6))) (.pi (.app (.bvar 6) (.bvar 1)) (.pi (.app (.bvar 6) (.bvar 1)) (.app (.bvar 7) (.app (.app (.app (.const 2 [.zero]) (.app (.const 4 []) (.bvar 9))) (.bvar 3)) (.bvar 2))))))) (.pi (.app (.const 4 []) (.bvar 6)) (.app (.bvar 6) (.bvar 0))))))))))
def auxType : Expr := (.pi (.sort (.succ .zero)) (.pi (.pi (.app (.const 4 []) (.bvar 0)) (.sort (.param 0))) (.pi (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 1))) (.sort (.param 0))) (.pi (.pi (.bvar 2) (.app (.bvar 2) (.app (.app (.const 5 []) (.bvar 3)) (.bvar 0)))) (.pi (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 3))) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 4) (.app (.app (.const 6 []) (.bvar 5)) (.bvar 1))))) (.pi (.app (.bvar 2) (.app (.const 1 [.zero]) (.app (.const 4 []) (.bvar 4)))) (.pi (.pi (.app (.const 4 []) (.bvar 5)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 6))) (.pi (.app (.bvar 6) (.bvar 1)) (.pi (.app (.bvar 6) (.bvar 1)) (.app (.bvar 7) (.app (.app (.app (.const 2 [.zero]) (.app (.const 4 []) (.bvar 9))) (.bvar 3)) (.bvar 2))))))) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 6))) (.app (.bvar 5) (.bvar 0))))))))))
def valueRhs : Expr := (.lam (.sort (.succ .zero)) (.lam (.pi (.app (.const 4 []) (.bvar 0)) (.sort (.param 0))) (.lam (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 1))) (.sort (.param 0))) (.lam (.pi (.bvar 2) (.app (.bvar 2) (.app (.app (.const 5 []) (.bvar 3)) (.bvar 0)))) (.lam (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 3))) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 4) (.app (.app (.const 6 []) (.bvar 5)) (.bvar 1))))) (.lam (.app (.bvar 2) (.app (.const 1 [.zero]) (.app (.const 4 []) (.bvar 4)))) (.lam (.pi (.app (.const 4 []) (.bvar 5)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 6))) (.pi (.app (.bvar 6) (.bvar 1)) (.pi (.app (.bvar 6) (.bvar 1)) (.app (.bvar 7) (.app (.app (.app (.const 2 [.zero]) (.app (.const 4 []) (.bvar 9))) (.bvar 3)) (.bvar 2))))))) (.lam (.bvar 6) (.app (.bvar 4) (.bvar 0))))))))))
def nodeRhs : Expr := (.lam (.sort (.succ .zero)) (.lam (.pi (.app (.const 4 []) (.bvar 0)) (.sort (.param 0))) (.lam (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 1))) (.sort (.param 0))) (.lam (.pi (.bvar 2) (.app (.bvar 2) (.app (.app (.const 5 []) (.bvar 3)) (.bvar 0)))) (.lam (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 3))) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 4) (.app (.app (.const 6 []) (.bvar 5)) (.bvar 1))))) (.lam (.app (.bvar 2) (.app (.const 1 [.zero]) (.app (.const 4 []) (.bvar 4)))) (.lam (.pi (.app (.const 4 []) (.bvar 5)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 6))) (.pi (.app (.bvar 6) (.bvar 1)) (.pi (.app (.bvar 6) (.bvar 1)) (.app (.bvar 7) (.app (.app (.app (.const 2 [.zero]) (.app (.const 4 []) (.bvar 9))) (.bvar 3)) (.bvar 2))))))) (.lam (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 6))) (.app (.app (.bvar 3) (.bvar 0)) (.app (.app (.app (.app (.app (.app (.app (.app (.const 8 [(.param 0)]) (.bvar 7)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))))))
def nilRhs : Expr := (.lam (.sort (.succ .zero)) (.lam (.pi (.app (.const 4 []) (.bvar 0)) (.sort (.param 0))) (.lam (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 1))) (.sort (.param 0))) (.lam (.pi (.bvar 2) (.app (.bvar 2) (.app (.app (.const 5 []) (.bvar 3)) (.bvar 0)))) (.lam (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 3))) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 4) (.app (.app (.const 6 []) (.bvar 5)) (.bvar 1))))) (.lam (.app (.bvar 2) (.app (.const 1 [.zero]) (.app (.const 4 []) (.bvar 4)))) (.lam (.pi (.app (.const 4 []) (.bvar 5)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 6))) (.pi (.app (.bvar 6) (.bvar 1)) (.pi (.app (.bvar 6) (.bvar 1)) (.app (.bvar 7) (.app (.app (.app (.const 2 [.zero]) (.app (.const 4 []) (.bvar 9))) (.bvar 3)) (.bvar 2))))))) (.bvar 1))))))))
def consRhs : Expr := (.lam (.sort (.succ .zero)) (.lam (.pi (.app (.const 4 []) (.bvar 0)) (.sort (.param 0))) (.lam (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 1))) (.sort (.param 0))) (.lam (.pi (.bvar 2) (.app (.bvar 2) (.app (.app (.const 5 []) (.bvar 3)) (.bvar 0)))) (.lam (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 3))) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 4) (.app (.app (.const 6 []) (.bvar 5)) (.bvar 1))))) (.lam (.app (.bvar 2) (.app (.const 1 [.zero]) (.app (.const 4 []) (.bvar 4)))) (.lam (.pi (.app (.const 4 []) (.bvar 5)) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 6))) (.pi (.app (.bvar 6) (.bvar 1)) (.pi (.app (.bvar 6) (.bvar 1)) (.app (.bvar 7) (.app (.app (.app (.const 2 [.zero]) (.app (.const 4 []) (.bvar 9))) (.bvar 3)) (.bvar 2))))))) (.lam (.app (.const 4 []) (.bvar 6)) (.lam (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 7))) (.app (.app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) (.app (.app (.app (.app (.app (.app (.app (.app (.const 7 [(.param 0)]) (.bvar 8)) (.bvar 7)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))) (.app (.app (.app (.app (.app (.app (.app (.app (.const 8 [(.param 0)]) (.bvar 8)) (.bvar 7)) (.bvar 6)) (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 0))))))))))))

def formerType : Expr := .pi (.sort one) (.sort one)
def valueType : Expr := .pi (.sort one) (.pi (.bvar 0) (.app (.const 4 []) (.bvar 1)))
def nodeType : Expr :=
  .pi (.sort one) (.pi (.app (.const 0 [.zero]) (.app (.const 4 []) (.bvar 0))) (.app (.const 4 []) (.bvar 1)))

def block : PublicBlock :=
  ⟨⟨0,1,[⟨⟨4,boxName,formerType⟩,0,
      [⟨⟨5,boxName.str "value",valueType⟩,1,valueRhs⟩,⟨⟨6,boxName.str "node",nodeType⟩,1,nodeRhs⟩],
      ⟨7,boxName.str "rec",recType⟩,false⟩],true,true⟩,
    [⟨⟨8,boxName.str "rec_1",auxType⟩,0,[⟨1,0,nilRhs⟩,⟨2,2,consRhs⟩]⟩]⟩

end VLean.FamilySoundness.NestedBox
