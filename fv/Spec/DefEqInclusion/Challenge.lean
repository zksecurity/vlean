/-
Every strengthened core equality is an original equality. On scoped subjects,
it also gives con-leche definitional equality at every compatible depth, if the
other judgments satisfy Agreement. The circuit may open at any fresh index.
Under a binder the proof maps that index to the current con-leche depth and
keeps the indices already present in either subject. Scope includes the types
carried by free variables. The parameter judgments are hypotheses, including
transport of reduction and both grades of inference under reindexing.

The pinned con-leche ConLeche/Rules/Rel.lean and its imports are part of the
trusted statement of this prototype. The link to the Rust rule and store rows
named in Spec.Rules.DefEqCore and Spec.Rules.Term is by inspection only.
.github/workflows/ci.yml runs fv/verify.sh with challenges/defeq-inclusion.json.
-/
import Spec.DefEqInclusion.Agreement

set_option autoImplicit false

namespace VLean.Inclusion

theorem restriction (p : Buses) (a b : Expr) (mode : Bool)
    (derivation : p.strengthened a b mode) : p.original a b mode := by
  sorry

theorem inclusion (p : Buses) (names : Names) (env : ConLeche.Env)
    (agreement : Agreement p names env) (a b : Expr) (mode : Bool)
    (derivation : p.strengthened a b mode) (depth : Nat)
    (leftScope : Scoped (fun i => i < depth) a)
    (rightScope : Scoped (fun i => i < depth) b) :
    ConLeche.Rules.DefEq env depth (term names id a) (term names id b) := by
  sorry

theorem binderWitness :
    ∃ (p : Buses) (names : Names) (env : ConLeche.Env),
      Agreement p names env ∧
      p.strengthened (.pi (.sort .zero) (.bvar 0))
        (.pi (.sort .zero) (.app (.lam (.sort .zero) (.bvar 0)) (.bvar 0))) true := by
  sorry

end VLean.Inclusion
