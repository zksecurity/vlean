/-
The recursive constructor case (direct-unary) of the specialized direct
rule, inspected at 1c75dc83. A recursive field has type C and the
constructor has type C → C. This path has no parameters or indices.

The nonrecursive constructor forms, ordered cursor shape and independent
equation checks are shared with Families.Direct. Rust uses a fold to
record whether a recursive constructor has appeared. The term rule
uses the ordered list of constructor flags. Slot ranks, spans, buses,
name-table reads, seals, commitments and axiom-set bookkeeping are
omitted.
-/
import Spec.Rules.Families.Direct

set_option autoImplicit false
namespace VLean.Core.Families

/-- The extra induction hypothesis is the motive applied to the field.
The result is the motive applied to the constructor at that field. -/
def directRecursiveMinor (major entry : Expr) (j : Nat) : Expr :=
  .pi major (.pi (.app (.bvar (j+1)) (.bvar 0))
    (.app (.bvar (j+2)) (.app entry (.bvar 1))))

/-- rule.rs:355–371. The recursive call applies the same recursor to the
entire prefix and then the field, in binder order. -/
def directRecursiveBody (major rec : Expr) (n j : Nat) : Expr :=
  let call := apps rec ((List.range (n+2)).reverse.map Expr.bvar)
  .lam major (.app (.app (.bvar (n-j)) (.bvar 0)) call)

inductive DirectRecursiveConstructor (ann : Nat → Option Nat) (before ΓR : Context)
    (b : Block) (m : Member) (l : Level) (j : Nat) (c : Constructor) (minor : Expr) : Bool → Prop
  | ordinary (step : DirectConstructor ann before ΓR b m l j c minor) :
      DirectRecursiveConstructor ann before ΓR b m l j c minor false
  | recursive
      -- rule/inductive.rs:493–502,514. The raw type is C → C.
      -- This form has no independent field check and does not exclude Prop.
      (fieldCount : c.numFields = 1)
      (typeShape : let head := Expr.const m.former.index (universes b.numUniverses 0)
        c.type = .pi head head)
      -- rule/inductive.rs:534–561. Both constants use the shifted universes.
      (minorShape : minor = directRecursiveMinor (directMajor b m)
        (.const c.index (universes b.numUniverses b.large.toNat)) j)
      -- rule/inductive.rs:563–582
      (bodyShape : LamPrefix m.recursor.type c.rhs (m.ctors.length+1)
        (directRecursiveBody (directMajor b m)
          (.const m.recursor.index (universes (b.numUniverses+b.large.toNat) 0)) m.ctors.length j))
      -- rule/inductive.rs:69–146,665–675. Each equation chooses a prefix.
      (equation : ∃ prefixVars fields openedRhs, DirectEquation ΓR b m c prefixVars fields openedRhs) :
      DirectRecursiveConstructor ann before ΓR b m l j c minor true

structure DirectRecursiveMember (roles : Roles) (ann : Nat → Option Nat)
    (before : Context) (b : Block) (m : Member) : Prop where
  -- rule/inductive.rs:195–227,348–419
  single : b.members = [m]
  noParams : b.numParams = 0
  noIndices : m.numIndices = 0
  nonempty : 0 < m.ctors.length
  -- The direct fold starts with false and sets its flag on the
  -- first recursive constructor. Admission reads its final value
  -- (rule/inductive.rs:373–385,460–464,656–661).
  recursive : b.recursive = true
  -- rule/inductive.rs:374–378. K requires a nonrecursive block.
  noK : m.isK = false
  shape : ∃ (l : Level) (minorTypes : List Expr) (flags : List Bool),
    -- rule/inductive.rs:356–364
    m.former.type = .sort l ∧
    ((Pos l ∧ b.large = true) ∨ (Zero l ∧ b.large = (m.ctors.length == 1))) ∧
    let ΓR := withTypes before b roles b.entries
    DirectRecursorShape ΓR b m minorTypes ∧
    flags.length = m.ctors.length ∧ flags.any id = true ∧
    ∀ j c minor flag, m.ctors[j]? = some c → minorTypes[j]? = some minor → flags[j]? = some flag →
      DirectRecursiveConstructor ann before ΓR b m l j c minor flag

end VLean.Core.Families
