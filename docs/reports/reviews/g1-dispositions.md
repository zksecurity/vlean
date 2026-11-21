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

## Independent G0 verification and resumed G1

The original report, including the coordinator's Nonempty addendum, was
copied byte-for-byte from target/g-run/g0-verification.md at c7c4ab5.
[Independent G0 verification](g0-independent-verification.md).

| Finding | Disposition |
|---|---|
| S1 and X.1. Numeric assignments | Section 5.1 now flags the judgment case for revision. Section 8.14.1 records the arbitrary-root Nonempty counterexample. Sections 4 and 6.2 of the catalog state the parametric argument for unsplit typing. |
| S2. Hidden interfaces | R1 in §8.14.3 existentially quantifies the derivation and its finite valid declaration basis in the common environment, including every primitive and block interface it uses. This proposal awaits the owner. |
| P1.1 and P1.2. Rank and bridge | The G2 gate now requires positive and negative export-rank tests including slots behind a closed subtree. G1 currently walks even the closed subtrees separately. Native rank-order and carried-type slot tests remain due. |
| P1.3. Block exclusion | 84f0793 checks admitted block-member slot kinds and explicit seals. The native direct-block fixture tests both directions. Staged and nested coverage remains due. The G2 gate names all three. |
| P1.4–P1.6. Split outputs | The native suite compares final declaration triples and export roots for cuts of all five kinds. It includes a cut in an axiom's statement, a theorem and definitions. The G3 gate now requires a theorem-statement cut, a universe parameter in the opening and positive axiom accounting inside an imported Check region. Those additional native cases are outstanding. |
| P1.7. Scope of refusal | Replay checks local schema, bound operands, positive providers, ranks, reached slots and the block exclusion. Missing before-root paths are Link failures. Assumptions and strict-root layout are publication checks. G1 has no claim on either later gate. |
| P2. Support | Accept the proposed explicit structural support-inclusion check for native Check, Infer and Red exports. It remains outstanding at the unsplit stop. The current rank argument and §12 require this invariant; it must use structural keys through carried types. |
| C1. Census costs | Section 8.14 now explicitly names the missing slot-authentication and rank-order costs. |
| C2. Bridge costs | G2 records open and closed hash row costs separately when measuring the bridge. |
| C3. Duplicate rows | Section 8.14 now recommends sharing equal nodes on renumbering when compatible with local binder witnesses. Duplicate rows remain valid under row 94. |
| W1–W3. Decisions | Row 93 now attributes the uncovered boundary choices to the drafters pending confirmation. Row 94 separates the owner's original words from their elaboration. The implementation authorization in row 92 accounts for the earlier row 56 hold. |
| W4–W6. Paper argument | Question 20 now cites both hashing sections. Rules §4.1 cites its metatheoretic dependencies. Section 12 records freshness for all subjects, the restrictions on id inequality, and support preservation. |
| X.2. Negative sort tests | Rules §§4 and 6.2 and the eta section give the zero lemma at symbolic parameters. Section 8.14.3 gives the branch audit and counts from 541 saved Init certificates. |
| X.3. R1 and R2 | Section 8.14.3 records the proposed junction in a common interpretation, abstract ranks, finite basis, and the limitation of numeric R2. The independent report's statement that no unsplit conclusion is false needs qualification for directed Red. Section 8.14.2 gives a checked example. |
| X.3. Conditional replay fixtures | The positive conditional Nonempty input and the companion honest proof-mode refusal remain outstanding. R1 would require an E-rooted producer for the offending assumption, which genuine Nonempty interfaces cannot supply. |

### Unsplit stop

The recorder emitted a declaration-only certificate from a source accepted
by Lean. Native replay checked one export conditional on seven declaration
imports, with 75 expressions and 144 rule rows. The export root was
`1c36ec1c618b93a133ced92d063cead92d03609365f485b33ac8d6d959714635`.
The pinned kernel checks in the fixture succeed at both levels. The final
application reduces to Nat at the parameter and is stuck at zero. Section
8.14.2 traces the exact local Red provider and gives the catalog inversion
argument at zero. [Lean fixture](../../../tests/lean/JudgmentSpecialization.lean).

At 0390ac4 eleven native tests selected by `cargo test -p vlean-refcheck
judgment_boundary` passed, with zero failures. They cover round trips of all
five kinds, structural variables, mixed ordering, digest and provider
mismatches, legacy equivalence, and a direct block. The mutation and
remaining fixture gates are incomplete. The old retained Std files also
need the appropriate hashing epoch for an acceptance comparison: a
pre-G1 v3 binary already rejected the first retained step9/std-final file
at its structural digest. No final corpus or release workspace regression
was claimed. G1 remains unchecked.

## Committed review at 0390ac4

The read-only reviewer checked the four native changes through 0390ac4.
Typed openings and admitted-slot block exclusion meet the previous hardening
requests. The review agrees with §8.14.2 about per-assignment head reachability.
The two typed consequences in §5.1 survive the PUnit specialization. Native
implementation can proceed independently of that operational wording.
[Unedited review](g1-typed-openings-review.md).

Its native coverage findings 1–6 concern admitted-slot order, each closed
digest use, block breadth, axiom accounting, assumed-only exports and loose
export operands. These remain G1 gates. Finding 7 assigns before-root paths,
publication checks and malformed AIR hash headers to their owning layers.
The hash helper and repeated closed-subtree work retain their earlier
dispositions. The proposed validity wording remains for the owner.

## Derivability review

The pair reviewed R1, R2 and the Nonempty premise by paper argument.
[Unedited analysis](g1-derivability-review.md).

1. Sections 8.14.1–3 distinguish validity at each numeric assignment from validity in generic well-formed contexts. A conditional assumption at a junction preserves its positional parameters.
2. The R2 table includes both data-branch sites, their consumers and measured level flags for the 541-certificate sample.
3. Rules §§4 and 6.2 now restrict the operational Red claim and universe specialization, and state the data-owner and field bounds used by projection and eta. These inherit the model obligations of rules §7.
4. R1 in §8.14.3 retains both valid slot witnesses at a shared address, local identifier tests and an unbounded well-founded tree. A literal store merge or substitution of universes is insufficient.
5. The uniformity lemma needed for numeric R2 remains open. The sample measures its branch cost only.
6. The reviewer's R3 proposal and the competing recommendations are recorded for the owner. G1 makes no selection among the three. The conditional rank-zero fixture, the singleton recursor example and genuine base membership have distinct acceptance conditions.
