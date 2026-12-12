/-
The compact substitution rules derive exactly the original Inst facts.
Soundness expands shortcuts into the relation used by term admission.
Completeness covers every original derivation, with the same input,
substitution, cutoff and result. The witness checks that a shortcut works
with a nonempty array. The original Inst relation mirrors
crates/vlean-circuit/src/rule.rs by inspection, with its source pin in
fv/nested-rule-sources.json checked by fv/verify.py. CompactInst is a
proposed replacement. This challenge establishes equivalence on decoded
expressions. Its implementation in the circuit and the inspection of that
implementation against these rules are separate steps.
-/
import Spec.CompactInst.Rules

set_option autoImplicit false

namespace VLean.CompactInst

open VLean.Core

theorem sound (e : Expr) (s : List Expr) (k : Nat) (out : Expr)
    (h : Core.CompactInst e s k out) : Inst e s k out := by sorry

theorem complete (e : Expr) (s : List Expr) (k : Nat) (out : Expr)
    (h : Inst e s k out) : Core.CompactInst e s k out := by sorry

theorem witness :
    Core.CompactInst (.app (.bvar 0) (.bvar 1)) [.sort .zero] 1
      (.app (.bvar 0) (.sort .zero)) := by sorry

end VLean.CompactInst
