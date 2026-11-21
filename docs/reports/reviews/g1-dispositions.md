# G1 findings and status

## Projection finding at the initial stop

Section 8.14.1 of DESIGN.md gives the one-parameter counterexample.
At that stop, the open issue was how an authenticated judgment justified the
data branch of a projection across universe assignments. Decision 95 subsequently adopted derivability. Strengthening
the validity predicate changes the implication claimed in section 5.1.
Changing the data-branch rule requires its own argument and measurements.
The run stopped before making either change.

For the concrete kernel check we used the v4.36.0 toolchain with asynchronous
elaboration disabled. We passed a definition of type `Nonempty Prop → Prop`
to `Lean.addDecl`. Its body was a lambda returning the raw field-zero
projection from its argument. The kernel reported `(kernel) invalid projection`
on `x.1`. At the same pinned version, `Nonempty.{1} Prop` elaborated and
`Nonempty.{1} Type` failed the argument-universe check.

At the initial stop (0cc5606) the implementation was partial. The joint native test
command passed 65 tests with zero failures. The independent Python vector
checker reported `86 cases, 164 fields, 0 mismatching cases`. The new
replay round trips and mutation tests had not been written. No G1 corpus
comparison, release workspace regression, or key-pin result was obtained.
The circuit intake at that commit refused all extended boundary certificates.
The native evidence below and DESIGN §8.14.4 record the results after resumption.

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
| S2. Hidden interfaces | R1 in §8.14.3 existentially quantifies the derivation and its finite valid declaration basis in the common environment, including every primitive and block interface it uses. Decision 95 adopted R1. |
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

## Native test evidence and dispositions after decision 95

Decision 95 supersedes the proposals above. Sections 5.1 and 8.14 now define
validity by finite catalog derivability under the tree's kernel key. Section
7.3 was compared byte for byte with f139d6a. Its contents agree.

The split helper removes a selected provider, redirects its consumer to rank
zero, opens the producer core in the second piece and checks both. Its glue
helper takes the two certificates, reinstates missing producer rows and the
positive-rank edge, and replays the result. It compares all three declaration
core fields and the commitment with the original. The structural-local fixture
also reinstates check-fvar in a store with different local ids and sharing.
These tests cover one cut at a time. Reassembly of genuinely different
interfaces at one address has the limitation recorded in §8.14.3.

| Review finding | Native evidence |
|---|---|
| Exact import and export bindings, both kinds of opening | All five kinds round-trip. Wrong kind, swapped operands, offsets, incorrect core limbs and exact provider-rank changes have distinct assertions. Mixed repetitions occupy separate positions. Each validated core has a parallel typed occurrence. |
| Slot eligibility through syntax | A constant inside a local's carried type fails at rank zero when it names an admitted slot. Exporting fails below or at its admission and passes above it. Removing the declaration opening for a projection owner fails. |
| Local identity and support | Accept duplicated type rows, repeated occurrences, two equivalent store ids in one piece, fresh ids across pieces, and distinct same-level locals. Refuse changes to recursive type or level, loose endpoints, invalid carried-type scope and a conditional result that adds a free variable. |
| Block isolation | Constructor-free, direct, family and nested blocks refuse both boundary directions. Slot-data and explicit seal tests distinguish the guards. A batch assuming a type of its own public or private nested member is refused. Imported members and quotient point admissions replay. |
| Closed hash use sites | Declaration import type and value, declaration export type and value, ordinary and block-relative structural hashes, iota's REC_RULE right-hand side, nested abstracted/matched templates and TemplateAbsent tails each refuse an open operand. The raw term helper computes encodings; store and endpoint checks enforce well-formedness. |
| Prop-family seal | JudgmentIndex disables automatic promotion of indices. Its non-Prop field is genuinely visible at an index and the honest seal has large=1. Replacing the Inst output with a structurally duplicate field id fails the exact Get premise. |
| Axiom accounting and statement cuts | The useAxiom proof cut retains its nonempty axiom set. The admitting piece refuses a missing proof value and a false empty bound. Other cuts include idProof's statement and a polyId opening with a universe parameter. |
| Nonempty | Both sides use genuine declaration imports. The piece with the assumed Infer replays conditionally and exports one Check. Removing the assumption fails its exact premise. The honest Infer from infer-const and infer-app selects proof mode and the data field fails the field-sort check. The absence of an E-rooted supplier is the catalog inversion argument of §8.14.1. |
| K intake and legacy inputs | Extended declaration-only spelling reproduces both public boundary values. Either kind of judgment occurrence yields the explicit G2 refusal. Legacy and extended declaration-only native results agree in JSON and bincode. |
| Later layers | A recomputed hash on a different opening denotes a different conditional assumption. Membership at the before root, cycles from E, changes to Link paths and strict layout belong to G2–G5. G1 has no AIR free-variable header independent of its store row. |

### What the negative tests compare

A changed kind, operand or positive rank requests a different rule premise in
an ordinary batch. Exact lookup refuses it if its local provider is missing.
Removing an imported premise of infer-check or proj-result-data gives the same
missing-premise diagnostic as omitting its ordinary provider. Open declaration
types, values, block hashes, recursor right-hand sides, nested recipes, loose
ranked subjects, invalid store attributes and false axiom bounds also fail in
a legacy batch. The ownership and rank checks at the judgment boundary can
exclude a placement even when the unsplit proof succeeds. These are explicit
cut limits in §8.14. A corrupt transported core, a malformed occurrence and an
omitted before-root path have no field to mutate in the unsplit certificate.
For those cases the honest local derivation remains a positive control.

### Mutation testing

Each experiment changed one check in an isolated source copy of the committed
native checker and ran the named integration test. The clean control passed.
All 17 single changes produced a failed test. Removing canonical-limb
validation caused the safe hash conversion to panic, which also fails the
test that requires a specific certificate refusal. The extra template bounds
give an early domain-specific refusal even when a later structural premise
could refuse the same malformed row.

| Changed native check | Test that failed |
|---|---|
| Remove the admitted block-member predicate | both_boundary_directions_exclude_block_admissions |
| Remove the explicit family and nested seal predicate | seal_without_admitted_slot_data |
| Skip the transported core comparison | import_header_and_domain_mismatches |
| Skip canonical-limb validation of the imported core | import_header_and_domain_mismatches |
| Skip expression-fact zero-offset validation | import_header_and_domain_mismatches |
| Skip structural support containment | structural_support_of_conditional_result |
| Skip the loose endpoint check | loose_index_and_level_offset |
| Skip public slot authorization | slot_in_carried_type_needs_strictly_prior_admission |
| Allow an admission at the export provider's own rank | slot_in_carried_type_needs_strictly_prior_admission |
| Skip traversal through the free-variable row in the slot walk | slot_in_carried_type_needs_strictly_prior_admission |
| Skip the exact local provider lookup | exact_provider_kind_operands_and_rank |
| Skip the positive provider rank check | exact_provider_kind_operands_and_rank |
| Ignore the actual local's level in its digest | structural_locals_and_carried_types |
| Ignore the actual local's carried type in its digest | structural_locals_and_carried_types |
| Skip TemplateAbsent's closed-tail check | nested_template_absence_and_matching_require_closed_operands |
| Skip the abstracted template's closure check | nested_template_absence_and_matching_require_closed_operands |
| Skip the matched template's closure check | nested_template_absence_and_matching_require_closed_operands |

The completed-admission lookup on an export duplicates a guarantee made by
the existing all-slots admission check at the start of Boundary::finish.
Rank-zero imports cannot satisfy a strict earlier admission rank. Removing
only this redundant lookup is consequently an equivalent mutation on reachable
replay states. The test for the strict ordering and authorization is reported
above. Imported-slot presence is independently enforced by Boundary::new.

## Final committed-code review at f958955

[Unedited final review](g1-final-native-review.md).

| Finding | Disposition |
|---|---|
| F1 | Sections 8.11 and rules §10 now specify the finite derivation with local slot witnesses. Section 8.14.3 states the induction on this derivation and the separate single-store construction for compatible witnesses. |
| F2 | Section 8.14.3 records the incompatible nested-recursor type witnesses allowed by decision 52. Neither literal replacement nor semantic validity proves the existence of a different ordinary one-store certificate in this case. The final reviewer found no counterexample to that existence statement. This is an open representation obligation for the stronger reading of the owner's criterion. |
| F3 | The filtered split-and-glue fixtures use common ids except for the structural-local fixture. An additional native experiment independently renumbered every store, including the slot for propAlias, and restored the red-delta provider using a structural map and shifted ranks. Section 8.14.4 records the result. G3 must exercise this in its own cutter. |
| F4 | Row 95 is now in Appendix A and contains both owner quotations. Row 94 contains the original quotation. Its elaboration is marked as drafting in §8.14. |
| F5 | The focused q−1/q/q+1 fixture measures replay's rank boundary. Reordering or raising ranks for actual planner cuts is a G3 measurement. |
| F6 | Declaration and recursor RHS cases exercise the earlier store closedness check. Structural digest and bldigest directly exercise rejection by the closed hasher. The new template checks run before structural joins. G2 must test its actual hash bus constraints. |
| F7 | At 1539bd4 the seal-only negative separately triggered the explicit seal guard. Single mutations 1 and 2 each failed their named test. |
| N1–N4 | Empty encodings have one interpretation each. K intake at 934282f allows extended declaration-only inputs. The certificate test checks the catalog against the enum. Rules §6 distinguishes direct premises from Infer through ProjResult. |

## Acceptance results

The native package command ran 94 tests across all binaries. Rust's final
three result lines are empty doc-test targets. The counts below give the
nonempty targets so the named filters can be checked.

| Command | Output |
|---|---|
| `cargo test -p vlean-hash -p vlean-cert -p vlean-refcheck` | 94 passed, 0 failed, 0 ignored (cert 19, hash 6, refcheck 69) |
| `python3 crates/vlean-hash/vectors/check.py crates/vlean-hash/vectors/vectors.json` | `86 cases, 164 fields, 0 mismatching cases`; the original 81 vector records agree with f139d6a |
| `cargo test -p vlean-refcheck judgment_boundary` | `28 passed; 0 failed; 0 ignored; 0 measured; 15 filtered out` in the replay integration target |
| `cargo test -p vlean-hash judgment_boundary` | `1 passed; 0 failed; 0 ignored; 0 measured; 5 filtered out` |
| `cargo test -p vlean-cert judgment_boundary` | Codec: 2 passed, 7 filtered out. Schema: 1 passed, 9 filtered out. |
| `cargo test -p vlean-circuit judgment_boundary` | `1 passed; 0 failed; 0 ignored; 0 measured; 133 filtered out` |
| `cargo fmt --all --check` | Exit 0 |

The native regression compared each input's complete pre-G1 and G1 replay
output. Scratch files are under `target/g-run/g1/`. Both
`cmp std-baseline.log std-final.log` and `cmp init-baseline.log init-g1.log`
there returned zero. Std's last line was `9996.bin: checked 1 exports conditional
on 1 imports; export root 38a3c23844bdf40d54c85b9b3613073f28f460d74b7740ad5c3af1c24d8646fb`.
Init's was `9800.bin: checked 1 exports conditional on 216 imports; export root
551eab4a4ddd50eb6d0516ce1a553b1518072300100bbf6e21998f4e3d5b0ba2`.
The paths are shortened here. The full-output digests, counts and separate
retained-file comparisons are in DESIGN §8.14.4. The Init comparison uses the
passing unit indices of shard 0/100. Its 42 previously capped units are
outside the saved passing corpus. The K, L, J0 and J key report compared
equal to `target/s1/final-keys.json` with `cmp`.

The workspace command ran once in isolation with the final code and tests
at 5c6070a. Later commits change documents only.

```sh
/usr/bin/time -f 'elapsed_seconds=%e exit=%x' -o target/g-run/g1/workspace.time \
  timeout --kill-after=10s 40m systemd-run --scope -q \
  -p MemoryMax=10G -p MemorySwapMax=0 \
  env CARGO_TARGET_DIR=/root/vlean/target CARGO_BUILD_JOBS=2 \
  RAYON_NUM_THREADS=8 RUST_TEST_THREADS=1 cargo test --release --workspace \
  >target/g-run/g1/workspace.log 2>&1
```

Across 52 targets, 472 passed, zero failed, and one was ignored. The ignored
test was the existing `measure_link`, which requires an emitted Init
certificate and its real_fit proof. The last target and timer reported

```text
   Doc-tests vlean_verify

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

elapsed_seconds=2324.06 exit=0
```

## Independent verification at 6ffce7c

The coordinator accepted G1 with changes to the fixtures and the paper
argument. The trusted replay algorithm passed the independent check.
[Independent report, unedited](g1-independent-verification.md).

| Finding | Resolution in G2 |
|---|---|
| T1 | The committed sparse-id producer for throughDelta and its Rust test exercise Red and DefEq cuts. The DefEq consumer contains none of the producer's digest, red-delta, defeq-red or defeq-symm rows. It checks its own declaration at shifted ranks. Glue matches the imported triple, maps the slot, type, value, constant head and level array into the consumer store, translates the rule fields and restores the positive-rank premise. The native checker and K debugger accept the independent pieces and the glued declarations and compare the complete output triples with the recorded declaration. |
| T2 | The carried-type negative hashes the actual type, with its slot inside a closed Pi. Both the private-shadow and block-self-type cases use the recorded type digest and the honest judgment core. Direct, empty, family and nested block controls use an independent LvlLeq(0,0), derived by leq-zero for the export. Results of repeated single-check mutations appear below. |
| T3 | The codec test passes mixed magic followed by a body with no boundary. The imported-slot membership test after Boundary::new is an equivalent mutation, as is the completed-admission lookup after the all-slots check. |
| T4 | The two-local fixture checks and imports y : x with x itself a local carrying a type. The rank fixture places the slot under a closed Pi in an open operand. A recorded eta derivation supplies an open red-app provider and a defeq-red consumer. All three run in native replay and the K debugger. |
| T5 | The Python checker explicitly raises ValueError for a free variable outside judgment mode. Previously its final unknown-kind branch raised a generic ValueError. The vector runner still agrees on all 164 expected fields. |
| W1 | DESIGN §8.14.3 identifies the rules §3.10 LInstS level-equivalence lemma and the pre-existing use in cross-batch declaration proofs. Compatible slot witnesses and cuts of one recording have a single-store realization. Question 24 retains the stronger mixed-interface representation statement. G3 checks one core per shared address in each split plan. |
| W2 | Appendix A row 92 contains the owner's quotation. The note about row 56 follows the table under coordinator attribution. |
| C1 | Both replay and K accept a reached ordinary declaration admitted strictly below the provider, whether or not that batch selects it for export. The consumer must authenticate the declaration separately. DESIGN §8.14 states both obligations. |

### Revised mutation results

These rows amend the mutation table above. Each source mutation ran in the
scratch native package, against the revised fixture and its honest core.

| Mutation | Test | Observation |
|---|---|---|
| M3, omit the FVAR type child from the slot walk | slot_in_carried_type_needs_strictly_prior_admission | The invalid import passed replay. The test failed at unwrap_err on Ok(CheckedBatch). |
| M5, omit admitted block-member slots from the exclusion predicate | both_boundary_directions_exclude_block_admissions | The direct block with an unrelated judgment passed replay. The test failed at unwrap_err on Ok(CheckedBatch). |
| Disable the complete block exclusion predicate | private_shadow_and_block_self_types_cannot_cross_a_boundary | The honest-core nested negative passed replay. Both the seal and slot predicates apply to this complete block. |
| U4, permit mixed magic with no boundary | judgment_boundary codec tests | The committed fixture checks the explicit representation refusal. |
| U6 and U9 | Slot presence and completed admission | Equivalent single deletions on reachable native states. Boundary::new and the complete admitted-slot pass supply the respective facts. |
| U7, omit the explicit loose-bvar guard | Loose operand fixtures | The review also observed a later core mismatch or missing provider. This diagnostic alone does not isolate the guard. K separately rejects a loose export trace. |
| U8, omit replay's zero-offset guard | Expression judgment offsets | Defence in depth. The hash-header constructor rejects the same input. K has literal zero expression offsets. |
| Omit the nested-template early free-variable tests | TemplateAbsent and both matched operands | Defence in depth. The closed expression hasher independently refuses the free variable. |

The G2 acceptance run passed 98 native tests. The scratch logs for the first
three mutation reruns are `target/g-run/g2/slot_in_carried_type_needs_strictly_prior_admission.mutation.log`,
`both_boundary_directions_exclude_block_admissions.mutation.log` and
`nested-block.mutation.log` in the same directory.
