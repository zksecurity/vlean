import Proof.Families.NestedRejectionHidden
import Proof.Families.NestedRejectionPriors
import Proof.Families.NestedRejectionWNat
import Proof.Families.NestedRejectionWNatPrior

/-!
# Rejection controls for the nested admission arm

The relaxed public nested certificate admits none of these blocks after a history that is itself
admitted (`listPrior_admitted`, `aliasPrior_admitted`, `wnatPrior_admitted`). The first three are
rejected by the Lean kernel, the last by con-leche's class agreement (K.53′):

* `betaHiddenRejected`: `inductive T | mk : (fun X => UserList X) T → T` after `UserList`;
* `letHiddenRejected`: `inductive T | mk : (let X := T; UserList X) → T` after `UserList`;
* `deltaHiddenRejected`: `inductive T | mk : Alias T → T` after `UserList` and
  `def Alias := fun X : Type => UserList X`.

* `wNatRejected`: `inductive T | node : W T Nat → W T N → T` after the canonical `Nat`,
  `inductive W (α β : Type) | mk : (β → W α β) → W α β` and `def N : Type := Nat`.

In the first three cases the declared-site premise `rootSites` fails: with the holes pinned by `root.holesRead`, the
`mk` field's head is a `lam`, a `let` whose body is not its variable, or a constant that the source view
does not list as an inductive. In the last, the seed frames of the classes `W T Nat` and `W T N`
record a copied `W.mk` row each; neither key is apart from the class `W T Nat` (apartness needs both
heads to be staged inductives, and `N` is a definition), so row selection makes both rows agree with
that class's walked datum through `teleRelB`, whose recursive field domain would be both `Nat` and `N`.
-/
