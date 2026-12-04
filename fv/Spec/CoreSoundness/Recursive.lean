import Spec.CoreSoundness.RecursiveStructure
import Spec.CoreSoundness.ProjectionTyping

set_option autoImplicit false
namespace VLean.CoreSoundness.Recursive

open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation)

def binderConditions : VLean.Core.Recursive.BinderConditions where
  -- added: the zero constructor is already present when the kernel packs a successor literal.
  packing s := NatCtorSlot s false
  -- added: literal typing uses the two previously installed natural constructors.
  natural := NatSlots
  -- added: literal typing uses the installed heads of the string expansion.
  string := StringSlots
  lam := fun inputs left right _ => ∃ u v comparisonMode,
    -- added: the opened bodies of a well-typed lambda comparison have types.
    (left ≠ right → Core.Recursive.Check inputs left u) ∧
    -- added: both bodies are typed in the context extended by the shared variable.
    (left ≠ right → Core.Recursive.Check inputs right v) ∧
    -- added: homogeneous body types compare in an independently chosen mode.
    (left ≠ right → u ≠ v → Core.Recursive.DefEq inputs u v comparisonMode)
  eta := fun inputs body codomain domain d _ => ∃ u expected comparisonMode,
    -- added: the opened body of a well-typed lambda has a type.
    Core.Recursive.Check inputs body u ∧
    -- added: applying the function to the fresh variable instantiates its codomain.
    Inst codomain [.fvar d domain] 0 expected ∧
    -- added: the opened body type converts to the application type in an independently chosen mode.
    (u ≠ expected → Core.Recursive.DefEq inputs u expected comparisonMode)

inductive ProjectionStep (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : Fact → Prop where
  | red_proj (c i : Nat) (x major out : Expr) (step : x = major ∨ Core.Recursive.Red facts x major)
      (row : ProjectionField ds c i major out) (closed : closedPair (.proj c i x) out) :
      ProjectionStep ds facts (.red (.proj c i x) out)
  | red_proj_string (c i : Nat) (x expanded major out : Expr) (str : String)
      (literal : x = .strLit str ∨ Core.Recursive.Red facts x (.strLit str)) (expand : Core.Recursive.StringExpansion facts str expanded)
      (step : expanded = major ∨ Core.Recursive.Red facts expanded major) (row : ProjectionField ds c i major out)
      (closed : closedPair (.proj c i x) out) : ProjectionStep ds facts (.red (.proj c i x) out)

inductive Row (env : Environment) (ds : ProjectionRows.Declarations) (facts : Fact → Prop) : Fact → Prop where
  | base {f : Fact} (rule : BaseRow env binderConditions facts f) : Row env ds facts f
  | structureEq {f : Fact} (rule : StructureStep env ds facts f) : Row env ds facts f
  | reduce {f : Fact} (rule : ProjectionStep ds facts f) : Row env ds facts f
  | check_proj (c i : Nat) (x out : Expr)
      (row : ProjectionType env ds (Core.Recursive.Check facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts) c i x out)
      (closed : closedPair (.proj c i x) out) : Row env ds facts (.check (.proj c i x) out)
  | infer_proj (c i : Nat) (x out : Expr)
      (row : ProjectionType env ds (Core.Recursive.Infer facts) (Core.Recursive.Infer facts) (Core.Recursive.Red facts) c i x out)
      (closed : closedPair (.proj c i x) out) : Row env ds facts (.infer (.proj c i x) out)

abbrev Provable (env : Environment) (ds : ProjectionRows.Declarations) := Derivation (Row env ds)

def Claims (V : Type _) [ConLeche.SetTheory V] (source : Environment) (ds : ProjectionRows.Declarations)
    (names : Names)
    (env : ConLeche.Env) (m : ConLeche.Model.EnvModel V env) (φ : ConLeche.Name → Nat)
    (r : Reindexing) : Prop :=
  let tr := term names r.index
  (∀ a b, Provable source ds (.red a b) → Scoped r.available a →
    ConLeche.Model.Rules.RedSem m.M φ r.depth (tr a) (tr b)) ∧
  (∀ a b mode, Provable source ds (.defeq a b mode) → Scoped r.available a → Scoped r.available b →
    ConLeche.Model.Rules.DefEqSem m.M φ r.depth (tr a) (tr b)) ∧
  (∀ a t, Provable source ds (.check a t) → Scoped r.available a →
    ConLeche.Model.Rules.InferSemFull m.M φ r.depth (tr a) (tr t)) ∧
  (∀ a t, Provable source ds (.infer a t) → Scoped r.available a →
    ConLeche.Model.Rules.InferSemIO m.M φ r.depth (tr a) (tr t))

end VLean.CoreSoundness.Recursive
