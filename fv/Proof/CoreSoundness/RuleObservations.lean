/-
Observations about derivations of the core judgments, used by proofs only: `Rooted` names the row
at the root of a derivation with derivations of its inputs, and `UsesIota`, `UsesGuard`,
`UsesProjection`, `UsesStructure` and `UsesProjectionTyping` select a particular root row.
`Base` is the derivation closure of the base rows alone. None of these is part of the admission
rules.
-/
import Spec.Rules.Judgments
import Spec.Rules.Families.NestedPublicLayout

set_option autoImplicit false

namespace VLean.Core
abbrev ProjectionType := ProjectionRows.TypeRow
end VLean.Core

namespace VLean.Core.Recursive
open VLean.Core

def Rooted (row : (Fact → Prop) → Fact → Prop) (step : (Fact → Prop) → Prop) : Prop :=
  ∃ inputs, step inputs ∧ ∀ f, inputs f → Derivation row f

abbrev Base (s : Environment) := Derivation (BaseRow s)

def UsesIota (s : Environment) (ds : RecursorRows.Declarations) (branch : IotaKind) (e t : Expr) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs => IotaStep s ds inputs branch e t

def UsesGuard (s : Environment) (ds : RecursorRows.Declarations) (k : RecursorRows.GuardKind)
    (e : Expr) (flag : Bool) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs => RecursorRows.GuardAt s ds (Core.Recursive.buses inputs) k e flag

-- Select the indicated constructor at the root of a derivation.

def UsesProjection (s : Environment) (ds : RecursorRows.Declarations)
    (kind : ProjectionRows.ReductionKind) (e t : Expr) : Prop :=
  Rooted (FullRow s ds) fun inputs =>
    ProjectionRows.Reduction ds.toDeclarations
      (Red inputs) (StringExpansion inputs) kind e t

def UsesStructure (s : Environment) (ds : RecursorRows.Declarations)
    (kind : StructureRows.EqualityKind) (a b : Expr) (mode : Bool) : Prop :=
  Rooted (FullRow s ds) fun inputs =>
    StructureStep s ds.toDeclarations inputs kind a b mode

def UsesProjectionTyping (s : Environment) (ds : RecursorRows.Declarations) (full : Bool) (c i : Nat) (x out : Expr) : Prop :=
  Core.Recursive.Rooted (FullRow s ds) fun inputs =>
    ProjectionType s ds.toDeclarations (if full then Core.Recursive.Check inputs else Core.Recursive.Infer inputs)
      (Core.Recursive.Infer inputs) (Core.Recursive.Red inputs) c i x out ∧ closedPair (.proj c i x) out

end VLean.Core.Recursive

namespace VLean.Core.Families.Nested.PublicCheck
open VLean.Core

def ruleView {before : Context} {groups : List SourceGroup} (src : Sources before groups)
    (p : PublicBlock) : ConLeche.Env :=
  extendView (ctorView src p) (recursorFormals p.original) (p.recursors.map (·.constant))

end VLean.Core.Families.Nested.PublicCheck
