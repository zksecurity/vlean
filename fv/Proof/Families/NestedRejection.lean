import Proof.Families.NestedRejectionHidden
import Proof.Families.NestedRejectionPriors

/-!
# Rejection controls for the nested admission arm

The relaxed public nested certificate admits none of these blocks, each rejected by the Lean kernel,
after a history that is itself admitted:

* `betaHiddenRejected`: `inductive T | mk : (fun X => UserList X) T → T` after `UserList`;
* `letHiddenRejected`: `inductive T | mk : (let X := T; UserList X) → T` after `UserList`;
* `deltaHiddenRejected`: `inductive T | mk : Alias T → T` after `UserList` and
  `def Alias := fun X : Type => UserList X`.

In each case the declared-site premise `rootSites` fails: with the holes pinned by `root.holesRead`, the
`mk` field's head is a `lam`, a `let` whose body is not its variable, or a constant that the source view
does not list as an inductive.
-/
