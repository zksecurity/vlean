# G0 review dispositions

## Early review of free-variable identity

The [early review](g0-locals.md) tested both context readings. Its first
counterexample applies to the old distinct-id interpretation. The owner
subsequently chose structural identity (decision 94). Under that decision the
two outputs in the example denote the same variable. The tests accept that
case and reject changing its fv-level or its recursively represented type.
Rules §4 argues conditional rules in the interpreted context, using inversion
there. It also checks the visibility bit against closure of the minor type.
This is a paper argument with the catalog's existing kernel metatheory
assumptions.

| Finding | Disposition |
|---|---|
| 1 and 2. Unused or non-injective telescope entries | No positions or entries are supplied. The operands determine the realized support recursively. Distinct ids for equal descriptors are valid. |
| 3. Bind the actual local's type | EXPR_FVAR reads d and A from the operand's own store row and absorbs the recursively checked digest of A. |
| 4. Closed-mode confusion | Declaration and block openings retain closedness checks; G1/G2 must reject an open type or value on these paths. |
| 5. Common environment | Section 8.14 includes block, quotient and pinned primitive interfaces in the checking closure. |
| 6. Scope exclusion | Inductive admissions stay separate from judgment boundaries in this first version. Quotient point admissions with fixed members do not require the exclusion. |
| 7. Support inclusion | Section 5.1 requires the invariant even for ill-typed subjects. Rank induction gives it at export and typed opening transports it at import. There is no separate membership table. |

The cost of open hashing is per distinct stored computation, with the same
encoding across occurrences. G2 measures this cost in actual padded traces.
