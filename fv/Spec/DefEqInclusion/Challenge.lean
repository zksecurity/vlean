/-
Every strengthened core equality is an original equality. On scoped subjects,
it also gives con-leche definitional equality at every compatible depth, if the
other judgments satisfy Agreement. The circuit may open at any fresh index.
Under a binder the proof maps that index to the current con-leche depth and
keeps the indices already present in either subject. Scope includes the types
carried by free variables. The parameter judgments are hypotheses, including
transport of reduction and both grades of inference under maps that preserve
strict order on the available indices. The witness instantiates these hypotheses
and compares two different lambdas whose opened bodies need full typing. In
that example the reduction bus has no lambda step, so the two lambdas must
pass through lambda congruence, possibly after symmetry.

The circuit does not check the premises marked “added”. Inclusion concerns the
strengthened rules. Restriction only shows they accept no more than the current rules.
Agreement does not hold for the real circuit judgments, so inclusion says nothing
about them yet. It is a prototype of the proof technique. Exact agreement of
outputs fails: the circuit simplifies levels in inferred types and delta reducts
through limax, lmax and linstls, while con-leche builds plain imax and substitution
forms and has no conversion rule. For pi (sort 0) (sort 0) the circuit infers sort 1
and con-leche infers sort (imax 1 1). Agreement's reindexing clauses also assume
renaming stability of con-leche relations that con-leche does not prove.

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
      (∀ (a b reduct : Expr), ¬p.red (.lam a b) reduct) ∧
      p.strengthened (.lam (.sort .zero) (.bvar 0))
        (.lam (.sort .zero) (.app (.lam (.sort .zero) (.bvar 0)) (.bvar 0))) true := by
  sorry

end VLean.Inclusion
