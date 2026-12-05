/- The quotient declarations as terms with positional universe parameters.
The three indices in template identify Eq, Quot and Quot.mk in the prefix.
The types are those in crates/vlean-hash/src/quotient.rs::build. -/
import Spec.Rules.Term
import ConLeche.Kernel.Name

set_option autoImplicit false
namespace VLean.Core.Admission.QuotientPackage

-- Four circuit roles. Quot.sound is an axiom and has no quotient admission row.
inductive Part where | former | ctor | lift | ind deriving DecidableEq

namespace TemplateSyntax

-- Mirror of the de Bruijn expressions and positional universes in
-- crates/vlean-hash/src/quotient.rs::build at e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.
-- The templates use de Bruijn binders and positional universe parameters.
-- The carrier has parameter 0 and the eliminator's target has parameter 1.
def boundVar := Expr.bvar
def applyTerm := Expr.app
def product := Expr.pi
def carrierSort := Expr.sort (.param 0)
def eliminatorSort := Expr.sort (.param 1)
def prop := Expr.sort .zero
def relation := product (boundVar 0) (product (boundVar 1) prop)
def bindCarrierAndRelation (body : Expr) := product carrierSort (product relation body)
def quotientAt (quot carrier relationVar : Nat) :=
  applyTerm (applyTerm (.const quot [.param 0]) (boundVar carrier)) (boundVar relationVar)
-- The eliminator function sends related representatives to equal results.
def respects (eq : Nat) :=
  product (boundVar 3) (product (boundVar 4)
    (product (applyTerm (applyTerm (boundVar 4) (boundVar 1)) (boundVar 0))
      (applyTerm (applyTerm (applyTerm (.const eq [.param 1]) (boundVar 4))
        (applyTerm (boundVar 3) (boundVar 2))) (applyTerm (boundVar 3) (boundVar 1)))))

end TemplateSyntax

open TemplateSyntax

def template (eq quot mk : Nat) : Part → Expr
  | .former => bindCarrierAndRelation carrierSort
  | .ctor => bindCarrierAndRelation (product (boundVar 1) (quotientAt quot 2 1))
  | .lift => bindCarrierAndRelation (product eliminatorSort
      (product (product (boundVar 2) (boundVar 1))
        (product (respects eq) (product (quotientAt quot 4 3) (boundVar 3)))))
  | .ind => bindCarrierAndRelation (product (product (quotientAt quot 1 0) prop)
      (product (product (boundVar 2) (applyTerm (boundVar 1)
        (applyTerm (applyTerm (applyTerm (.const mk [.param 0]) (boundVar 3)) (boundVar 2)) (boundVar 0))))
        (product (quotientAt quot 3 2) (applyTerm (boundVar 2) (boundVar 0)))))

def memberName : Part → ConLeche.Name
  | .former => .str .anonymous "Quot"
  | .ctor => .str (.str .anonymous "Quot") "mk"
  | .lift => .str (.str .anonymous "Quot") "lift"
  | .ind => .str (.str .anonymous "Quot") "ind"

def eqType : Expr := product carrierSort (product (boundVar 0) (product (boundVar 1) prop))

end VLean.Core.Admission.QuotientPackage
