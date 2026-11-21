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

## Independent review of the initial specification at 1636b92

The [committed-draft review](g0-first-specification.md) predates decision 94.

| Finding | Disposition |
|---|---|
| F1. One local id could supply two positions | Decision 94 removes position selection entirely. EXPR_FVAR absorbs the checked type of that exact store row. Two parent lookups for the same row must yield the same structural encoding under binding. A changed level or type must fail to match the producer. |
| F2. Cost of pruning | G3 and G4 record item count, paths, padded cells and fit. The planner prefers homogeneous subtrees; the circuit still accepts mixed batches. Partial or early pruning must itself fit and compose. |
| F3. Mixed entry transport | Section 8.14 defines the intermediate plan occurrence record and forbids whole mixed-batch tokens in a strict publication. |
| F4. Repacking | G3 segregates block admissions and schedules the rank-zero declaration basis before judgment consumers. G4 counts fit under those constraints. |
| F5. Negative tests | Section 8.14 covers loose bounds, nonzero offsets for expression facts and a mutated EXPR_FVAR opening. LvlLeq takes only levels. Position vectors do not exist in the selected format. |
| F6. Scope of binding | Sections 7.2, 7.4(c), question 20 and decision 93 now identify the extension. The computational assumption remains explicit. |

The G1 test naming, row 56 attribution, hashing version label, definition
of an unauthenticated slot address, export rank policy, strict publication
audit and S2/S3 key incompatibility are stated at their use sites. The strict
root decision is row 84. Row 85 records unresolved decisions.

## Independent review of structural identity at d03ec854

The [final G0 review](g0-structural-identity.md) found no soundness defect
in decision 94. Its findings have the following dispositions.

| Finding | Disposition |
|---|---|
| 1. Implicit closedness of the existing hash bus | G2 uses a separate OpenExprHash relation, and native replay distinguishes the same domains. Closed reuse requires fvb=0 and flows from ExprHash to OpenExprHash. Slot eligibility still covers the entire subtree. Tests cover import type/value, export, BlockHash, recursor rhs and nested-template consumers. |
| 2. Interpretation closure | Section 5.1 requires both well-formedness of the checking closure and truth of the judgment in that environment. A bad primitive interface used by the producer can invalidate its judgment even if the consumer never opens that primitive. |
| 3. Typed conversion | Section 5.1 gives the typed IsDefEq reading, including equal types up to conversion, and the typed preservation statement for Red. |
| 4. Positive gates | G1 and G2 require successful checks with different local ids across pieces, duplicate type rows, different types at the same level, and repeated variables. |
| 5. Field membership | The Prop-family fixture in section 8.14 requires successful large elimination in the original certificate and rejection of a duplicate-id result-index mutation. Either the exact opening or checked closing can catch the mutation. |
| 6. Subtree pruning | Publication selects judgment-free retained subtrees and verifies the complete strict after layout. |
| 7. Export slot availability | Require an imported slot or a completed public admission strictly below the positive judgment provider rank. This conservative choice permits a direct induction and may require reranking or moving a piece. |
| 8. Remaining terminology | Section 8.14 now quantifies over every ordering within a level, specifies a universe-parameter assignment, and distinguishes structural variable identity from id sharing required by Abs. |
| 9. Tag domains | Both summary tables in hashing.md §3 include 27, 57, 73 and 90. Question 20 records the binding assumption and where to find the domain counts. |
| 10. Creation of admission locals | Rules §4 distinguishes the typing/comparison premise from the justification of recursor locals by the checked construction. |
| 11. Indivisible blocks | The cutter's limits explicitly include inductive block admission. G4 must account for this when measuring the repacked strict graph. |

G0 closes the paper specification. No real split proof, new verifier key,
or revised strict coverage count was produced in this step.
