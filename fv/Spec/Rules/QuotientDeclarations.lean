/- The quotient declarations as terms with positional universe parameters.
The three indices in template identify Eq, Quot and Quot.mk in the prefix.
The types are those in crates/vlean-hash/src/quotient.rs::build. -/
import Spec.Rules.Term
import ConLeche.Kernel.Name

set_option autoImplicit false
namespace VLean.Core.Admission.QuotientPackage

-- Four circuit roles. Quot.sound is an axiom and has no quotient admission row.
inductive Part where | former | ctor | lift | ind deriving DecidableEq

-- Mirror of the de Bruijn expressions and positional universes in
-- crates/vlean-hash/src/quotient.rs::build at e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.
-- In the templates below, b, app and pi build syntax. su and sv are the
-- positional universes of the carrier and eliminator target. q applies the
-- quotient to its carrier and relation under the surrounding binders.
private def b := Expr.bvar
private def app := Expr.app
private def pi := Expr.pi
private def su := Expr.sort (.param 0)
private def sv := Expr.sort (.param 1)
private def prop := Expr.sort .zero
private def relation := pi (b 0) (pi (b 1) prop)
private def bind (body : Expr) := pi su (pi relation body)
private def q (quot α r : Nat) := app (app (.const quot [.param 0]) (b α)) (b r)
-- The eliminator function sends related representatives to equal results.
private def respects (eq : Nat) := pi (b 3) (pi (b 4) (pi (app (app (b 4) (b 1)) (b 0))
  (app (app (app (.const eq [.param 1]) (b 4)) (app (b 3) (b 2))) (app (b 3) (b 1)))))
def template (eq quot mk : Nat) : Part → Expr
  | .former => bind su
  | .ctor => bind (pi (b 1) (q quot 2 1))
  | .lift => bind (pi sv (pi (pi (b 2) (b 1)) (pi (respects eq) (pi (q quot 4 3) (b 3)))))
  | .ind => bind (pi (pi (q quot 1 0) prop)
      (pi (pi (b 2) (app (b 1) (app (app (app (.const mk [.param 0]) (b 3)) (b 2)) (b 0))))
        (pi (q quot 3 2) (app (b 2) (b 0)))))

def memberName : Part → ConLeche.Name
  | .former => .str .anonymous "Quot"
  | .ctor => .str (.str .anonymous "Quot") "mk"
  | .lift => .str (.str .anonymous "Quot") "lift"
  | .ind => .str (.str .anonymous "Quot") "ind"

def eqType : Expr := pi su (pi (b 0) (pi (b 1) prop))

end VLean.Core.Admission.QuotientPackage
