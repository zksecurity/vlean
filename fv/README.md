# Formal verification

Core soundness interprets scoped checking, inference, reduction and equality
in a con-leche set model under explicit lookup agreements. Term admission
constructs such a model, including its lookup agreements, for covered histories
whose axioms are satisfiable in sequence. It covers ordinary points and four
protected point definitions, unprotected single-member families including
general recursive ones, canonical Eq and Bool, and the four quotient steps.
Sequential satisfiability ranges over all interpretations consistent with
earlier axiom choices, not just least fixed points.

These are results about rules on terms, not about circuit execution, hashing
or batch verification. The Rust mirror was inspected at PR #62. Reserved Nat,
List, String, Char and the arithmetic primitives are outside the soundness
claim. A separate witness shows Nat admission with its three address roles.

Run the checks from the repository root:

    python3 fv/verify.py

The script checks trusted imports, compares the explicit reserved point values
and family identities against the Lean reference exports, and checks each
challenge against its solution. The autoParam definition depends on Lean.Syntax
and is outside the admitted fragment.

Read the trusted files in this order:

1. Spec/Rules/Term.lean and Spec/Rules/Environment.lean define the terms and
   declaration lookups. JudgmentRules.lean and Judgments.lean give the core
   rules.
2. Spec/CoreSoundness/Translation.lean and Spec/CoreSoundness/Agreements/ for
   the translation and its interface with the model.
3. Spec/CoreSoundness/Claims.lean and Spec/CoreSoundness/Challenge.lean
   for the semantic conclusions.
4. Spec/TermAdmission/PointDeclarations.lean, Spec/Rules/Families.lean,
   Spec/TermAdmission/Admitted.lean and Spec/TermAdmission/Challenge.lean for
   admitted histories. Reserved.lean and ReservedFamilies.lean hold the identity
   records and use the translation in step 2.
