# Formal verification

Core soundness interprets scoped checking, inference, reduction and equality
in a con-leche set model under explicit lookup agreements. Term admission
constructs such a model, including its lookup agreements, for covered histories
whose axioms are satisfiable in sequence. It covers ordinary points and four
protected point definitions, unprotected single-member and mutual families,
canonical Eq, Bool and Nat, and the four quotient steps. The raw admission
history includes nested blocks, but the soundness theorem does not cover them.
See the [nested rule map and experiments](experiments/nested-class-agreement/NestedRuleAudit.md).
Sequential satisfiability ranges over all interpretations consistent with
earlier axiom choices, not just least fixed points.

These are results about rules on terms, not about circuit execution, hashing
or batch verification. The Rust mirror was inspected at PR #62. Canonical
Nat supplies literal typing, reduction between literals and constructors, and
Nat.rec successor reduction when the major reduces to Nat.succ and meets the
natural safety guard. Reserved List, String, Char and
the arithmetic primitives are outside the soundness claim. A separate
witness admits canonical List and reads both constructor pins.

Run the checks from the repository root:

    python3 fv/verify.py

The script checks trusted imports, compares the explicit reserved point values
and family identities against the Lean reference exports, and checks each
challenge against its solution. The autoParam definition depends on Lean.Syntax
and is outside the admitted fragment.

Locality remains proved in Proof/CoreLocality/Theorems.lean, but is no longer a
comparator challenge.

The admission statement still uses an internal model. A covered history can
admit an ordinary axiom named `Quot.sound` at a different type, but con-leche's
`constantsOf` reads that name as the canonical quotient axiom. An alias can
force the two incompatible types on the same constant. The checked example is
Proof/TermAdmission/PublicModelCounterexample.lean.

Read the trusted files in this order:

1. Spec/Rules/Term.lean and Spec/Rules/Environment.lean define the terms and
   declaration lookups. JudgmentRules.lean and Judgments.lean give the core
   rules.
2. Spec/CoreSoundness/Translation.lean and Spec/CoreSoundness/Agreements/ for
   the translation and its interface with the model.
3. Spec/CoreSoundness/Claims.lean and Spec/TermAdmission/Challenge.lean
   for the semantic conclusions.
4. Spec/TermAdmission/PointDeclarations.lean and Spec/Rules/Families.lean
   for declaration steps, including Families/Recursive.lean and
   Families/Mutual.lean for recursive blocks. Under
   Spec/TermAdmission, Admitted.lean and Challenge.lean give admitted
   histories and their claims. Reserved.lean and ReservedFamilies.lean
   hold the identity records and use the translation in step 2.
