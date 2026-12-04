import Spec.CoreSoundness.Translation

set_option autoImplicit false
namespace VLean.CoreSoundness.AccExample

abbrev b := Expr.bvar
def apps (head : Expr) (args : List Expr) := args.foldl Expr.app head
def family (u : Level) (α relation index : Expr) := apps (.const 12 [u]) [α,relation,index]
def introTerm (u : Level) (α relation index lower : Expr) := apps (.const 13 [u]) [α,relation,index,lower]
def relationType := Expr.pi (b 0) (.pi (b 1) (.sort .zero))

-- The two binders of the recursive constructor field are y and a proof of r y x.
def lowerType (u : Level) (depth : Nat) :=
  Expr.pi (b depth) (.pi (apps (b depth) [b 0,b 1]) (family u (b (depth+2)) (b (depth+1)) (b 1)))

def former (u : Level) := Expr.pi (.sort u) (.pi relationType (.pi (b 1) (.sort .zero)))
def constructorType (u : Level) := Expr.pi (.sort u) (.pi relationType
  (.pi (b 1) (.pi (lowerType u 2) (family u (b 3) (b 2) (b 1)))))
def motiveType (v u : Level) := Expr.pi (b 1) (.pi (family u (b 2) (b 1) (b 0)) (.sort v))
def minorType (u : Level) := Expr.pi (b 2) (.pi (lowerType u 3)
  (.pi (.pi (b 4) (.pi (apps (b 4) [b 0,b 2]) (apps (b 4) [b 1,apps (b 2) [b 1,b 0]])))
    (apps (b 3) [b 2,introTerm u (b 5) (b 4) (b 2) (b 1)])))
def recType (v u : Level) := Expr.pi (.sort u) (.pi relationType (.pi (motiveType v u) (.pi (minorType u)
  (.pi (b 3) (.pi (family u (b 4) (b 3) (b 0)) (apps (b 3) [b 1,b 0]))))))
def rhs (v u : Level) :=
  let recursiveCall := apps (.const 14 [v,u]) [b 7,b 6,b 5,b 4,b 1,apps (b 2) [b 1,b 0]]
  let hypothesis := Expr.lam (b 5) (.lam (apps (b 5) [b 0,b 2]) recursiveCall)
  Expr.lam (.sort u) (.lam relationType (.lam (motiveType v u) (.lam (minorType u)
    (.lam (b 3) (.lam (lowerType u 4) (apps (b 2) [b 1,b 0,hypothesis]))))))

end VLean.CoreSoundness.AccExample
