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

-- Both interpretations use these row constructors. The circuit supplies True for
-- each optional condition. The soundness theorem supplies the extra checks.
structure FullConditions where
  core : CoreConditions
  etaArity : Nat → List Level → Prop
  firing : RecursorRows.Row → Prop
  kCheck : RecursorRows.Row → Expr → Prop
  representative : QuotientRows.Row → Level → Prop

def transcribedFull : FullConditions where
  core := transcribedCore
  etaArity _ _ := True
  firing _ := True
  kCheck _ _ := True
  representative _ _ := True

def iotaBuses (ds : RecursorRows.Declarations) (inputs : Fact → Prop) (arity : Nat → List Level → Prop) :
    RecursorRows.Buses :=
  { buses ds inputs with etaMajor := StructureRows.EtaMajorWith arity ds.toDeclarations (DefEq inputs) (Infer inputs) (Red inputs) }

inductive FullRowWith (conditions : FullConditions) (s : Environment) (ds : RecursorRows.Declarations)
    (inputs : Fact → Prop) : Fact → Prop where
  | core {f : Fact} (row : RowWith conditions.core s ds.toDeclarations inputs f) :
      FullRowWith conditions s ds inputs f
  | iota {k : RecursorRows.IotaKind} {e t : Expr}
      (row : RecursorRows.ReductionWith conditions.firing conditions.kCheck s ds (iotaBuses ds inputs conditions.etaArity) k e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | lift {e t : Expr} (row : QuotientRows.ReductionWith conditions.representative s (Red inputs) (DefEq inputs) .lift e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | ind {e t : Expr} (row : QuotientRows.Reduction s (Red inputs) (DefEq inputs) .ind e t) :
      FullRowWith conditions s ds inputs (.red e t)
  | guard {w : Expr} {flag : Bool} (row : RecursorRows.Guard s ds (buses ds inputs) w flag) :
      FullRowWith conditions s ds inputs (.stuck w flag)

abbrev FullRow := FullRowWith transcribedFull

abbrev Full (s : Environment) (ds : RecursorRows.Declarations) := Derivation (FullRow s ds)

-- A base derivation uses the same constructors and has no declaration-family steps.
abbrev Base (s : Environment) := Derivation (BaseRow s transcribedBase)

end VLean.Core.Recursive

namespace VLean.Core.Circuit
abbrev Red (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Red (Recursive.Full s ds)
abbrev Check (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Check (Recursive.Full s ds)
abbrev Infer (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Infer (Recursive.Full s ds)
abbrev DefEq (s : Environment) (ds : RecursorRows.Declarations) := Recursive.DefEq (Recursive.Full s ds)
abbrev Normal (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Normal (Recursive.Full s ds)
abbrev Stuck (s : Environment) (ds : RecursorRows.Declarations) := Recursive.Stuck (Recursive.Full s ds)
abbrev NatSafe (s : Environment) (ds : RecursorRows.Declarations) := Recursive.NatSafe (Recursive.Full s ds)
abbrev StringExpansion (s : Environment) (ds : RecursorRows.Declarations) := Recursive.StringExpansion (Recursive.Full s ds)
end VLean.Core.Circuit
