# Formal verification

The nested arm states the planned replacement of circuit admission. Rust at
the pinned revision still implements the kernel-style private pipeline. Pins
on those Rust files trigger re-inspection of proof-side audit material; they
do not establish a mirror link for the replacement. The nested part of the
theorem says nothing about the circuit until the replacement is implemented.
The owner requires the replacement's soundness proof before that Rust change.

Term admission proves that a covered admitted history has a con-leche set
model of `constantsOf (translate h.declarations)`. The translation uses the
names carried by the declarations and positional universe parameter names.
Each published theorem contributes a constant whose type is inhabited in
the model.

The public theorem does not interpret individual `Check`, `Infer`,
`DefEq` or `Red` derivations on open terms. It makes no claim about rules
that require declarations outside the coverage predicate of the applicable theorem.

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

Coverage includes ordinary points, five protected definitions, unprotected
single-member and mutual families, canonical Eq, Bool, Nat and List, the four
quotient declarations and canonical `Quot.sound`. It also covers the six
structural Nat definitions `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`,
`Nat.beq` and `Nat.ble`, plus `Nat.shiftLeft`. It includes public nested
certificates with unprotected names and authenticated `autoParam` over a
preceding nested `Lean.Syntax.missing` witness. The base theorem excludes
the protected String and Char declarations, and the seven additional
certificate-backed Nat definitions. The shifts are compiled structurally
in the reference export but use con-leche's certificate path.

The separate `soundnessCertified` and `soundnessCertifiedStandard` theorems
include `Nat.div`, `Nat.mod`, `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`
and `Nat.shiftRight`. The `soundnessStrings` and `soundnessStringsStandard`
theorems also apply to admitted histories containing `String`,
`String.ofList`, `Char` and `Char.ofNat` whose steps use the string literal
rules. The string challenge witnesses the exact `Char` and `Char.ofNat`
declarations. A history containing the exact `String` and `String.ofList`
then checks, infers, expands and compares the Unicode literal `"λ"`.
All three coverage predicates include authenticated `autoParam` and the public
nested replacement rule. The nested challenge gives covered models for Rose
after UserList, a mutual block with two distinct outside keys, a block nested
through an earlier nested Box, and an ordinary family that consumes autoParam
after a toy nested Syntax declaration. It also pins an auxiliary iota step,
the exact-arity annotation controls, and rejection of nested declarations named
Nat. See the [nested rule map and experiments](experiments/nested-class-agreement/NestedRuleAudit.md).

The two extensions each require a closed, decidable statement that
con-leche's checker accepts the corresponding generated prelude.
`fv/verify.py` evaluates each acceptance check using Lean's IR interpreter
and runtime rather than the kernel. The three permitted axioms are unchanged,
and the original theorems require neither acceptance premise.

Canonical Nat enables literal typing, reduction between literals and
constructors, and the successor iota row with its natural-safety guard. A
covered history admits the exact exported Nat.add and its dependencies,
then reduces `Nat.add 1 1` to `2`. Separate histories authenticate `Nat.sub`,
`Nat.mul`, `Nat.pow`, `Nat.beq` and `Nat.ble` and exercise their literal
rows, including subtraction truncated to zero and both Boolean results.
A covered history also admits `Nat.shiftLeft` and exercises its ordinary
literal row and the zero-left row, with the latter shifting by `2^48`
to exceed the ordinary row's two-limb limit. These witnesses do not use
either acceptance premise.
The arithmetic challenge separately witnesses admitted histories and literal
rows for all seven certificate-backed operations that are outside `Covered`.
Division and modulus exercise both ordinary and zero-divisor rows. In these
histories and the witnesses for `Char.ofNat` and the Unicode literal,
object-language axioms supply some dependency proofs. The theorem pins bind
their types, not their proofs. A separate witness admits the exact `Char`
block with only standard axioms and gives a model under the string
acceptance premise. It stops before `Char.ofNat` and `String`.
The proof-side theorem `reservedNatDivStandardWitness` admits the exact
`Nat.div` without stand-in axioms and gives a model under the arithmetic
acceptance premise. Its proof checks all 34 theorem bodies against the export.
The proof-side theorem `reservedStringStandardWitness` admits exact `String`
and `Char` families and `String.ofList` without stand-in axioms. It gives a
model under the string acceptance premise. Its proof checks all 50 theorem
bodies against the exports. The history does not require `Char.ofNat` and
does not witness the Unicode literal rules under standard axioms.
A proof-side prefix lemma derives `ArithmeticCertificate.Accepted` from
`StringCertificate.Accepted`, without evaluating the checker in the kernel.
The List witness reads both constructor pins and exhibits a model.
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

Use `python3 fv/verify.py --list-challenges` to list the challenge names,
and `python3 fv/verify.py --challenge <name>` to run one comparator with
all the shared checks. `python3 fv/verify.py --proof-side` runs the shared
checks and the sandboxed build and axiom check for the registered proof-side
theorems. It checks theorem presence and transitive axiom dependencies, not
statement identity against a separate Spec. An invocation without a selection
runs both sets of checks. CI runs the comparator jobs and the proof-side job
in parallel on every pull request.
The source checks catch common forms of elaboration-time file I/O, path
escapes and effectful commands such as `#eval` in Spec and Proof before any
build. They are a regression tripwire. The cold comparator sandbox provides
isolation in CI.

The script checks trusted imports, compares the reserved records with Lean
reference exports and con-leche pins, and runs the comparator. The arithmetic
admission records are regenerated from `tests/lean/NatArithmetic.ndjson`,
including the declaration identities the Rust addresses depend on. The pure
con-leche checker verifies the structural definitions and their recurrence
equations in a 33-declaration auxiliary. The history model reuses its exact
authenticated records. The history must still contain every dependency
of each pinned identity. The auxiliary supplies any guard dependencies
that are not already required by that identity. A ten-declaration
extension checks the pinned `Nat.shiftLeft` value and its two certificates
and reuses the authenticated Mul and HMul records. The script also
regenerates the certified preludes from `NatArithmetic.ndjson` and
`LiteralAdmission.ndjson` and checks their acceptance. The string closure is
generated from `LiteralAdmission.ndjson`, with shared identities compared
against `NatArithmetic.ndjson`. The Rust test
`cli_hash_matches_all_reserved_pins` compares the hashes of those exports
with the circuit's pin table.
The core rule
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
