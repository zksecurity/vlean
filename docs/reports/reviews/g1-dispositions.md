# G1 findings and status

## Blocking specification finding

Section 8.14.1 of DESIGN.md gives the one-parameter counterexample.
The owner needs to settle how an authenticated judgment justifies the
data branch of a projection across universe assignments. Strengthening
the validity predicate changes the implication claimed in section 5.1.
Changing the data-branch rule requires its own argument and measurements.
The run stopped before making either change.

For the concrete kernel check we used the v4.36.0 toolchain with asynchronous
elaboration disabled. We passed a definition of type `Nonempty Prop → Prop`
to `Lean.addDecl`. Its body was a lambda returning the raw field-zero
projection from its argument. The kernel reported `(kernel) invalid projection`
on `x.1`. At the same pinned version, `Nonempty.{1} Prop` elaborated and
`Nonempty.{1} Type` failed the argument-universe check.

The committed implementation is partial. At 0cc5606 the joint native test
command passed 65 tests with zero failures. The independent Python vector
checker reported `86 cases, 164 fields, 0 mismatching cases`. The new
replay round trips and mutation tests had not been written. No G1 corpus
comparison, release workspace regression, or key-pin result was obtained.
The circuit intake refuses extended boundary certificates.

## Design review at f139d6a

The design review assessed structural identity and the boundary mechanism.
Its verdict predates the projection finding in 8.14.1 and does not address
that example. The following dispositions describe code at 0cc5606 by
inspection. The missing replay fixtures and mutation evidence remain G1 gates.
[Unedited design review](g1-design-review.md).

| Finding | Disposition at the stop |
|---|---|
| 1. Transported core | Replay recomputes the typed triple, compares its digest with the canonical transported core before inserting the fact, and folds the computed triple. |
| 2 and S1. Slot eligibility | Each operand walk visits constant slots, projection owners and carried types regardless of cached digests. At rank zero only an imported slot qualifies. An admitted slot needs a completed provider strictly below the export provider rank. The two rank-order fixtures are outstanding. |
| 3. Block exclusion | Both occurrence lists trigger the rule-name check, including for constructor-free blocks and family and nested seals. Imported inductive members and point quotient admissions are eligible. Coverage of provisional rows and the suggested admitted-slot test need negative fixtures. |
| 4. Open hashing | Open and closed expressions have disjoint cache keys. The open computation reads the actual free-variable row and checks loose bound variables at the endpoints. The per-use-site closed-mode tests remain outstanding. |
| 5. Exact ranked lookup | Positive-rank membership uses the ordered tuple of the selected kind and offsets. The local provider's rank is already checked against the caller's rank limit. A requested export rank outside that limit cannot have a matching provider. |
| 6 and S2. Schema, widths and duplicates | The two expression offsets must be zero. Both level offsets use the certificate's 28-bit natural range. Hashing section 3 defines R as 2^28 for K and B as 2^30 for native hash headers. The same R bounds the two offset fields independently. Declaration slot uniqueness is preserved. Repeated judgments occupy distinct positions in the fold or tree. The G2 AIR still needs its range and multiplicity checks. |
| 7. Typed replay result | Open. The input certificate retains the discriminators. CheckedBatch exposes ordered triples without discriminators. A downstream consumer that needs occurrence types must have the authenticated typed openings before it can publish a mixed result. |
| 8. Legacy equivalence | Legacy decoding and the native suites passed. The paired legacy and extended declaration-only replay comparison is outstanding. Mixed commitments iterate the original occurrence sequences. |
| 9. Type binding | An imported slot can authenticate an address without binding a local type. Only a successful type binding provides the constant-type fact. |
| 10. Specific refusals | Boundary::new checks the block exclusion before computing any judgment core. Tests asserting each specific refusal and corresponding mutation evidence remain outstanding. |
| 11. Hash vectors | The two vector runners agree on five additional judgment cases. Duplicate store IDs and cross-piece variable identity still require replay fixtures. |
| S3 and Q1. Publishing a locally admitted dependency | Current replay requires completion below the provider rank. It permits the declaration to be published elsewhere. Section 8.14 requires the consuming piece to import it and G3 to arrange its availability. This reading adds no same-piece publication condition. |
| S4. Opaque addresses | A declaration's typed info opening distinguishes its triple from a judgment triple. An opaque address alone does not make that comparison. The local core-mismatch and Link membership tests have separate obligations. |

The extended binary marker and legacy decoder are in place. An explicit JSON
null selects the legacy spelling. In-memory validation also rejects simultaneous
legacy lists with entries and an extended boundary.

## Committed-code review at 0cc5606

The reviewer inspected the three implementation commits and followed the
rank, hash, slot, and block-seal checks in source. The review did not test
the conditional projection premise documented later at e611124. Its verdict
therefore leaves the arbitrary-before-root counterexample open.
[Unedited committed-code review](g1-committed-code.md).

| Finding | Disposition |
|---|---|
| 1. Native replay coverage | Open at the soundness stop. The design-review dispositions identify the missing positive fixtures, specific refusals and mutation checks. The codec and vector tests exercise transport and hashing only. |
| 2. Block exclusion | The reviewer traced each current block admission to a listed rule or a required seal. Accept the suggested admitted-slot check for hardening when implementation resumes. Test admitted inductives, constructors and recursors, including nested members, alongside positive imported-member and quotient cases. |
| 3. Typed replay results | Open. Preserve the occurrence kind and its checked opening through the section 7.8 plan boundary before consuming mixed output in publication. |
| 4. Empty boundary spellings | Omission or JSON null selects the legacy lists. An explicit empty mixed boundary selects empty sequences and requires empty legacy lists. Each accepted encoding determines one ordered pair of sequences. The circuit currently refuses every explicit mixed boundary. The paired native equivalence test from design finding 8 is still due. |
| 5. Hashing malformed expression trees | The term helper computes encodings. Trusted replay checks carried-type scope in Stores and endpoint loose bounds in judgment_operand. Callers validating an entry need both checks. Negative fixtures for those preconditions remain due. |
| 6. Duplicate offset check and closed-subtree work | Keep the native diagnostic and the public hash helper's header check. Open hashing currently revisits closed subtrees and checks slots at every occurrence's rank. Reusing a cached digest would still require that availability check. |

The G1 checkbox remains open. The review introduced no change to the trusted
code or accumulator statement.
