# Formal verification

Core soundness interprets scoped checking, inference, reduction and equality
in a con-leche set model under explicit lookup agreements. Term admission
constructs such a model, including its lookup agreements, for any admitted
point history whose axioms are satisfiable in sequence. The table in
Spec/CoreSoundness/Challenge.lean lists what applies to these histories.
Special literal, primitive, projection typing and reduction, iota, quotient
and structure rules need declaration facts these histories cannot supply.

These are results about rules on terms, not about circuit execution, hashing
or batch verification. The Rust mirror was inspected at PR #62. Family and
quotient admission are not part of the term-admission soundness claim.

Run the checks from the repository root:

    python3 fv/verify.py

The script checks trusted imports, compares the four explicit reserved
definitions against the Lean reference exports, and checks each challenge
against its solution. The autoParam definition depends on Lean.Syntax and
is outside the admitted fragment.

Read the trusted files in this order:

1. Spec/Rules/ contains the rules and reserved-declaration identity data. Start with
   Spec/Rules/Term.lean and Spec/Rules/Environment.lean for terms and
   declaration lookups, then JudgmentRules.lean and Judgments.lean for the rules. The reserved records use
   the translation in step 2.
2. Spec/CoreSoundness/Translation.lean and Spec/CoreSoundness/Agreements/ for
   the translation and its interface with the model.
3. Spec/CoreSoundness/Claims.lean and Spec/CoreSoundness/Challenge.lean
   for the semantic conclusions.
4. Spec/TermAdmission/PointDeclarations.lean, Spec/TermAdmission/Admitted.lean and
   Spec/TermAdmission/Challenge.lean for admitted histories.
