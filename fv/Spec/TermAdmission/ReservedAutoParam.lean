/- The reserved `autoParam` wrapper, recognized from declared names and public data alone.

Rust pins the full identity of `autoParam` (the declaration `fun (α : Sort u) (_ : Lean.Syntax) => α`
at one universe, with `Lean.Syntax` itself identified by its block address). The helper below
checks a weaker, purely declared reading of that identity:

* the point is named `autoParam`, at one universe, typed
  `(α : Sort u) → (s : Syntax) → Sort u` for a slot `s` and valued `fun α _ => α` with the same `s`;
* `s` is the former of a member of some PRIOR nested public block of zero universes and zero
  parameters, named `Lean.Syntax`, one of whose constructors is that former's name suffixed `missing`
  with type `const s []` and no fields.

The pinned identity implies this reading, so no authentic `autoParam` is rejected. The reading is
intentionally wider: it consults no structure of `Lean.Syntax` beyond its name and its nullary
`missing` constructor. Unfolding needs only the identity body, which ignores the second argument.
Consuming the annotation additionally needs an inhabitant named by the second domain's name
suffixed `missing`, at that domain's type and with no universe parameters. The helper supplies
exactly that witness. The standalone Boolean helper below is used by
`pointMatchesWithAutoParam` over exactly the nested blocks preceding the point. -/
import Spec.TermAdmission.PointDeclarations
import Spec.Rules.Families.NestedPublicData
import ConLeche.Kernel.Name

set_option autoImplicit false
namespace VLean.Core.Admission.Reserved
open VLean.Core.Families.Nested (PublicBlock)

def autoParamName : ConLeche.Name := .str .anonymous "autoParam"

def leanSyntaxName : ConLeche.Name := .str (.str .anonymous "Lean") "Syntax"

/-- The complete raw type and body, with the prior Syntax slot explicit.
`verify.py` renders these at the declared Syntax name and compares the
result with the reference export. -/
def autoParamType (syntaxSlot : Nat) : Expr :=
  .pi (.sort (.param 0)) (.pi (.const syntaxSlot []) (.sort (.param 0)))

def autoParamBody (syntaxSlot : Nat) : Expr :=
  .lam (.sort (.param 0)) (.lam (.const syntaxSlot []) (.bvar 1))

/-- A prior nested block declares `Lean.Syntax` at slot `s`, with a nullary `missing` constructor. -/
def syntaxWitness (s : Nat) (p : PublicBlock) : Bool :=
  p.original.numUniverses == 0 && p.original.numParams == 0 &&
    p.original.members.any fun m =>
      m.former.index == s && m.former.name == leanSyntaxName &&
        m.ctors.any fun c =>
          c.name == m.former.name.str "missing" && c.numFields == 0 &&
            match c.type with
            | .const t [] => t == s
            | _ => false

/-- The point is the `autoParam` wrapper over a `Lean.Syntax` declared by a prior nested block. -/
def autoParamMatches (prior : List PublicBlock) (d : Point) : Bool :=
  d.name == autoParamName && d.universes == 1 &&
    match d.type, d.value with
    | .pi (.sort (.param 0)) (.pi (.const s []) (.sort (.param 0))),
      .definition (.lam (.sort (.param 0)) (.lam (.const t []) (.bvar 1))) =>
        s == t && prior.any (syntaxWitness s)
    | _, _ => false

end VLean.Core.Admission.Reserved
