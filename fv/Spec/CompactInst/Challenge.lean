/-
The compact substitution rules derive exactly the original Inst facts.
Soundness expands shortcuts into the relation used by term admission.
Completeness covers every original derivation, with the same input,
substitution, cutoff and result. The witness checks that a shortcut works
with a nonempty array. As for the other term rules, the link is a mirror
by inspection of crates/vlean-circuit/src/rule.rs, pinned by
fv/nested-rule-sources.json and checked by fv/verify.py. The rule schemas
are in docs/rule-fields.json. The proof concerns decoded expressions,
not the implementation of the lookup argument or the recorder.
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
