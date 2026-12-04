import Spec.Rules.Recursive

set_option autoImplicit false
namespace VLean.Core.Recursive

def buses (ds : RecursorRows.Declarations) (facts : Fact → Prop) : RecursorRows.Buses where
  red := Red facts
  infer := Infer facts
  eq := DefEq facts
  stuck := Stuck facts
  natSafe := NatSafe facts
  etaMajor := StructureRows.EtaMajor ds.toDeclarations (DefEq facts) (Infer facts) (Red facts)
  stringExpansion := StringExpansion facts

inductive FullRow (s : Environment) (ds : RecursorRows.Declarations) (inputs : Fact → Prop) : Fact → Prop where
  | core {f : Fact} (row : Row s ds.toDeclarations inputs f) : FullRow s ds inputs f
  | iota {e t : Expr} (row : RecursorRows.Reduction s ds (buses ds inputs) e t) :
      FullRow s ds inputs (.red e t)

  | quotient {k : QuotPin} {e t : Expr}
      (row : QuotientRows.Reduction s (Red inputs) (DefEq inputs) k e t) : FullRow s ds inputs (.red e t)

  | guard {w : Expr} {flag : Bool} (row : RecursorRows.Guard s ds (VLean.Core.Recursive.buses ds inputs) w flag) :
      FullRow s ds inputs (.stuck w flag)

abbrev Full (s : Environment) (ds : RecursorRows.Declarations) := Derivation (FullRow s ds)

end VLean.Core.Recursive
