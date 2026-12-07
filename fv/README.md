# Formal verification

Term admission proves that a covered admitted history has a con-leche set
model of `constantsOf (translate h.declarations)`. The translation uses the
names carried by the declarations and positional universe parameter names.
Each published theorem contributes a constant whose type is inhabited in
the model.

The public theorem does not interpret individual `Check`, `Infer`,
`DefEq` or `Red` derivations on open terms. It makes no claim about rules
that require declarations outside `Covered`.

The standard axiom predicate exempts the exact signatures of `propext`,
`Classical.choice` and `Quot.sound` with their canonical prerequisites.
One admitted history contains all three, with canonical Eq, Iff, Nonempty
and the four quotient entries. Other axioms require a value in their declared
type in every model of the preceding declarations that agrees with the earlier choices.
A choice must allow the later choices. With only standard axioms, no record
in the translated history can have type `∀ p : Prop, p`. If that history
declares the canonical `False` eliminator, no record can have type `False`
either. A witness admits the empty `False` family and its generated recursor,
then admits a theorem and a definition. Both records appear in the
translated history.

Coverage includes ordinary points, four protected definitions, unprotected
single-member and mutual families, canonical Eq, Bool and Nat, the four
quotient declarations and canonical `Quot.sound`. It excludes nested
declarations and the protected List, String, Char and arithmetic primitives.
Raw admission includes nested blocks, and a separate challenge witnesses
the public Rose block and an auxiliary iota step. See the
[nested rule map and experiments](experiments/nested-class-agreement/NestedRuleAudit.md).
Canonical Nat enables literal typing, reduction between literals and
constructors, and the successor iota row with its natural-safety guard. A
separate witness admits canonical List and reads both constructor pins.
With canonical Eq and an unprotected enumeration, another witness shows
that in every public model the constructors have distinct values and
the recursor on either constructor computes its data-valued minor.

The model reads declarations using con-leche's existing reader.
`sorryAx` is not protected. An axiom with that name still needs an axiom
choice even though the reader omits its record. A definition whose value
mentions any constant with that name contributes its
type but not its defining equation. Theorems and opaque declarations
also contribute their types, not their values.

These results concern term-level rules, not circuit execution, hashing or
batch verification. The challenge header lists the five premises not yet
checked by Rust on main, including authentication of the complete
`Quot.sound` record. Draft [PR #66](https://github.com/zksecurity/vlean/pull/66)
implements them and is not merged. Rust already checks equation closure.

Run the checks from the repository root.

    python3 fv/verify.py

The script checks trusted imports, compares the reserved records with Lean
reference exports and con-leche pins, and runs the comparator. The core rule
soundness and locality results, and the internal model interfaces used to
prove admission soundness, are under `Proof/`. They are not separate
comparator challenges.

Read the trusted rules and statements in this order.

1. `Spec/Rules/Term.lean`, `Environment.lean`, `JudgmentRules.lean` and
   `Judgments.lean` define terms, lookups and core rules.
2. `Spec/Rules/Families.lean` and `Spec/TermAdmission/PointDeclarations.lean`
   define family and point steps. `Spec/TermAdmission/Admitted.lean` gives
   the admission history, with reserved records in `Reserved.lean` and
   `ReservedFamilies.lean`.
3. `Spec/CoreSoundness/Translation.lean` translates expressions.
   `Spec/TermAdmission/Translation.lean` produces con-leche declarations.
   `PublicAxioms.lean` and `Coverage.lean` give the premises for the public
   theorems in `Spec/TermAdmission/Challenge.lean`.
