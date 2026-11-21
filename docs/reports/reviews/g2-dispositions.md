# G2 kernel judgment boundaries

The design review examined the recursive digest, rank, support and occurrence
relations against 6ffce7c and the working implementation. The second review
examined the committed constraints at ade46c7. The third examined the changes
through 8c1204b, including the two declaration occurrence buses. None found a
soundness defect. The later commits change fixtures, measurements, reports
and the witness diagnostic for an out-of-order child. The historical G2 key and constraints are those of 8636618. Decision 98 revised the boundary at ece0041.
[Design review](g2-design-review.md).
[Committed constraints review](g2-committed-code.md).
[Final delta review](g2-final-delta.md).

## Historical G2 review findings

| Design finding | Disposition |
|---|---|
| F1, result support | G2 enforced replay's positive-rank Check/Infer/Red support containment even for conditional imports with an underivable hypothesis. Decision 98 removed the check and its internal fvar-key sets. Before that removal they used AXSET's exact union and singleton relations. The conditional negative reached the AIR debugger. DESIGN §10.21 measures the quadratic cost on a spine. |
| F2, slot availability | A shared node provides an upper bound on the admitted ranks below it. Every child, including a carried type, must fit the parent bound. The witness uses the exact maximum. |
| F3, block exclusion | The required exports row supplies the single batch mode. Admitted block-member slots and both seal rules look up zero. The remaining admission helpers must complete against these slots or seals under checklist item 13. Adding checks to every helper would change the local replay predicate for incomplete witnesses. Empty, direct, staged, nested and seal-only controls exercise the chosen predicate. |
| F4, occurrences | A live import step consumes exactly one judgment opening keyed by position and core. The opening is a fixed provider. The export leaf consumes its selected positive-rank opening. Duplicating a judgment core at different import positions succeeds. |
| F5, witness refusals | The shared parity harness sends every buildable negative trace to the debugger, including traces with missing providers. It records width and witness refusals separately. Post-generation mutations below cover the bindings even where honest witness construction stops early. |
| F6, AIR count | Row 97 records separate constructor and kind AIRs. K uses 224 of 256 possible child AIRs. L uses 1,992 of 2,000 registered columns under the leaf preset. The local census limit of 224 is an implementation decision awaiting owner confirmation. |
| F7, address source | Open and closed digest computations both use the existing authenticated Address relation. Slot availability also consumes the constrained slot row. |
| F8, leaf bridge | Closed-to-open bridging is limited to BVAR, SORT, NAT and STR leaves with zero free-variable bound. Compound closed subtrees, free-variable carried types, constants and projection owners use the recursive open relation. |
| F9, duplicate declaration entries | 8636618 gives each imported slot exactly one occurrence and each selected admitted slot exactly one leaf. Both formerly more-permissive cases have rebuilt trace tests. |

| Committed-code finding | Disposition |
|---|---|
| F1 | The intake test now solely compares the two declaration-only transports. All five judgment kinds use the shared replay/debugger suite. Honest positive pieces and independent negative tests cover both directions. |
| F2 | The current inventory, four pins, registered budgets and real recursion measurements are in DESIGN §§8.13 and 10.21. The Link test inventory changed by one generated verifier column and one equation. |
| F3 | The semantic mutation table below covers the indicated cases with native replay, trace construction and debugger outcomes recorded separately. |
| F4 | DESIGN §8.14.4 dates the G1 refusal and §8.14.5 describes the implemented K. |
| F5 | G2 used an AXSET binding assumption for support. Decision 98 removes it from §12 item 10. |
| F6 | Row 96 records the coordinator decision and its pending owner acknowledgment. Row 93 retains its original attribution. Mixed-interface single-store realization is question 24. |
| F7 | K's trace generator may issue an early encoding or hash error. A successfully built trace must pass the AIRs even without running native replay first. Each test run logs where each certificate-level refusal occurred. |
| F8 | The position is included in JudgmentExport. A leaf fixes it to its selected index. Changing that position alone produces a missing lookup. Unused export openings provide no local assumptions. |

| Final delta finding | Disposition |
|---|---|
| D1 | The repeated import test rebuilds every remaining count, intermediate accumulator and public fold. The repeated leaf test rebuilds its parent, powers table and public root. Each explicitly checks the missing named occurrence bus. Two more tests toggle the selected flag on an admitted slot with and without a leaf. |
| D2 | DESIGN §§8.12, 8.13, 10.21 and Appendix A row 97 record the inventory, reason, room in each preset and pending owner confirmation. |
| D3 | DESIGN §8.14.5 and §12 specify BatchMode, declaration occurrence buses, digest domains and AXSET binding for support. Rules §10 records the difference between deriving support from a valid assumption and checking a conditional export. |
| D4 | Removed the generic filler-error assertions from the transport parity test. Dedicated tests check core mismatches, missing providers and the ranked export lookup. |
| D5 | Each invalid certificate now logs the native reason and whether rejection occurred in width checks, the witness or the AIR debugger. Negative post-generation tests separately target the occurrence, header, digest and closed-consumer relations. |

## Historical G2 negative fixtures and inventory

The parity harness executes the native replay fixtures inside the circuit
test binary. On a positive it runs the AIR debugger and compares both public
values. On a buildable negative it supplies the generated matrices to the
debugger even when their interaction counts have missing providers. The
post-generation hook runs before the auxiliary range, permutation, set
and multiplicity traces are finalized.
[Tests](../../../crates/vlean-circuit/src/tests/judgment_boundary.rs).

| Change | Expected observation and test |
|---|---|
| Delete an absorbed opening, delete an import occurrence and rebuild the empty fold, or change its position | JudgmentImport fails to balance in rebuilt_openings. Repeated genuine judgment occurrences are accepted when separately absorbed. |
| Duplicate a declaration row or leaf, recompute its fold/tree, or toggle the slot's export selection | Duplicate occurrences fail on DeclarationImportOccurrence or DeclarationExportOccurrence. Selected slots without leaves and leaves without selected slots also fail the debugger. |
| Change kind, operand, order, level offset or provider rank | Shared exact_provider_kind_operands_and_rank tests require a matching ranked tuple. Rank zero cannot re-export an assumption. Rebuilt openings change the selected kind, export rank and position. |
| Change a Check header to a nonzero offset | Rebuilt openings compute the invalid header with the primitive hash, then rebuild the address, core and public fold. The fixed zero-offset opening cannot serve the occurrence. |
| Change a free variable's type or level | Structural-local cases compare the recomputed core with the honest opening. Repeated variables, duplicate type rows, fresh ids and same-level locals of distinct types pass. A second reached local includes the digest of its own type. Altered open or closed digest records with matching rebuilt public hashes fail the debugger. |
| Change a reached rank or insert a local slot into an imported judgment | The zero-bound case and the q−1, q, q+1 comparison go through a closed Pi under the open operand. The debugger rejects locally admitted import dependencies and exports at or before the slot rank. An independently changed open-hash bound also fails. |
| Export a new right-hand free variable via a conditional Check/Infer | The G2 support test failed the debugger. Decision 98 makes this conditional example a positive control. |
| Substitute an open digest at a closed port | Declaration type, value and export, block-relative digest, REC_RULE RHS and nested abstracted/matched/TemplateAbsent ports are audited at their compiled rule members. Twelve post-generation mutations feed a genuine open digest to the named ports, including the separate plain and block-relative claims. Each requires the exact missing closed (id,digest) or (block,id,digest) tuple as well as debugger refusal. Shared reference fixtures also exercise each consumer with an open operand. |
| Select the wrong branch of an occurrence or tree leaf | An import info/core swap fails. A judgment leaf switched to a declaration and a changed export index each fail the debugger. The four real K proofs include both a mixed tree and a judgment-only tree. |
| Combine unrelated judgment entries with an inductive admission, or change the single mode | Empty, direct, staged and nested batches exercise import and export. The seal-only control also exercises the native guard. The mode mutation and authentic whole-block cases fail the circuit. Imported inductive members and a quotient point admission pass. |
| Duplicate a field id at the Prop-family seal | The original JudgmentIndex has large=1 and passes. Replacing the exact Inst result by its structural duplicate loses Get and fails the debugger. |
| Supply the conditional Nonempty Infer, remove it, or use honest proof mode | The conditional piece passes K under its declared assumption. Removing the import leaves a missing Infer. Honest proof mode refuses the non-Prop projected result. The test exercises the existing projector unchanged. |
| Remove any scalar constraint root or registered interaction from a touched AIR | The historical inventory fingerprint removes and restores each compiled entry in turn on three deterministic field windows. Each nonzero equation deletion changes the field residual sum, each message deletion changes the bus/weight/payload/count field sum, and deleting a constant zero changes the registered count. |

The expected field sums and counts are frozen measurements from the reviewed
DAG. They detect missing entries and are supplemented by the semantic tests
and native comparison above. They do not independently derive the entire
rule catalog. The totals include pre-existing entries in the touched AIRs.
[Per-AIR counts and field expectations](../../../crates/vlean-circuit/src/tests/judgment-field-probes.txt).

| Tables | Scalar roots | Signed interaction slots |
|---|---:|---:|
| imports | 52 | 8 |
| exports | 18 | 5 |
| export-leaf | 7 | 7 |
| slot-store | 44 | 40 |
| open-expression | 61 | 134 |
| judgment-import | 28 | 93 |
| judgment-export | 38 | 126 |
| group-admission | 316 | 284 |
| group-nested-seal | 170 | 304 |
| Total | 734 | 1001 |

## Acceptance commands and measurements

The production K tests use app(24). Each heavy proof ran serially in a
memory-limited systemd scope. The two declaration-only reference probes used
the same v3 input certificates as S1. The filtered piece proof test also
verified each proof's public values against native replay.

| Command or comparison | Output tail or result |
|---|---|
| `cargo test -p vlean-circuit judgment_boundary -- --nocapture` | `37 passed; 0 failed; 1 ignored; 0 measured; 133 filtered out; finished in 42.49s` |
| `cargo test -p vlean-hash -p vlean-cert -p vlean-refcheck` | 98 passed across 15 targets, 0 failed, 0 ignored |
| `python3 crates/vlean-hash/vectors/check.py crates/vlean-hash/vectors/vectors.json` | `86 cases, 164 fields, 0 mismatching cases` |
| `cargo test --release -p vlean-circuit judgment_piece_proof -- --ignored --nocapture` | `1 passed; 0 failed; 0 ignored; 0 measured; 170 filtered out; finished in 133.64s` (four verified production K proofs) |
| `cargo test --release -p vlean-join judgment_boundary_production_key_pins` | `1 passed; 0 failed; 0 ignored; 0 measured; 20 filtered out; finished in 18.68s` |
| `cargo run --release -p vlean-join --example keys` | The emitted K, L, J0 and J key file matches the committed inventory, SHA-256 207ec1ca104a2c952619cfc1f1ef2ae33a5620167942a1a98998a4f3ae1d0280. |
| `real_fit kernel` on 1383 and 25900 | Produced and verified both reference K proofs. The padded cell increases were 404 and 840 respectively. |
| `cargo test --release -p vlean-link tests::measure_link -- --ignored --exact` with 25900 and its new K proof | `1 passed; 0 failed; 0 ignored; 0 measured; 71 filtered out; finished in 39.96s` |
| `target/release/examples/measure fit-j0 fit-l.proof`, then `target/release/examples/measure fit-j fit-j0.proof` | Both calls exited 0. Generated and verified the two root Replace proofs under internal parameters. |

The unrounded per-proof JSON and the acceptance logs are in
`target/g-run/g2/`. DESIGN §10.21 records all old and new pin limbs, security
calculations, preset fit, proof times, peaks, widths and cost samples.
[Production keys](../g2-keys.json).

| Saved inputs | Count | Native byte comparison with pre-G1 | G2 AIR debugger |
|---|---:|---|---|
| Std v3 | 1,022 | Identical, SHA-256 770a502467094642a1985a7c5b0cf0c044678abb564eab788c606605bcabe79b | All export roots equal |
| Init passing shard 0/100 | 544 | Identical, d90509b1dc572c0a0a0428d73aa50aa61164cd8ceb6ecf1c90c80ba968d05250 | All export roots equal |
| Retained v3 | 29 | Identical, 86ac17be4982a34d529115222836d38e226887f790776fca890740aa4b45729e | All export roots equal |
| Retained pre-v3 | 1,563 | Identical refusal messages, e7017c0135f46e0927458edc43cc72955d0350b53f473235ccc1c604a2fda709 | Native historical-format gate |


Of 55 invalid native fixture invocations, 30 produced matrices that the
debugger refused. These include all eight combinations of an unrelated
judgment with a complete direct, empty, staged or nested block, strict rank
scope, wrong provider tuples, support containment and both conditional
projection controls. Twenty-five stopped in the witness. Eleven had an
incorrect judgment core, nine requested a closed digest of a free variable,
one had a noncanonical limb, one used a nonzero expression offset, one loose
import also had an incorrect core, one omitted a required slot opening and one
was an incomplete block. The post-generation tests bypass these intake
paths. The per-invocation messages are in `boundary-complete.log`.

## Implementation decisions and G3

The export scope requires a completed declaration strictly below the judgment
provider. The producer may leave that declaration out of its public exports.
G3 must ensure the later consumer can authenticate its own declaration
opening. Plans from one recording must agree on the complete core for a
shared address. For arbitrary glued abstract derivations with differing
universe spellings, literal single-store realization remains open under
question 24. The abstract derivation induction and the recorded-cut case
are the coordinator's basis for accepting G1.

The original G2 proposal left representation of slot scope and conditional
export support to implementation. K threads one maximum rank and one
canonical set handle with each recursive expression digest. The census rises
from 203 to 224 AIRs. At 32 distinct Pi domains the support relations cost
354,240 padded cells compared with 4,108 for the open expression hashes
and 196 for the exported Check opening. Cut budgets need node sharing, set
cardinalities, hash permutations and independent power-of-two table padding.
The real proofs cover small application K statements and one declaration-only
recursive pipeline. G3 owns scheduling, composing and dropping intermediate
judgments from the final accumulator.


## Isolated release workspace regression

The final source and tests are at e6753d9. Subsequent commits update
documents. This run had its own 10 GiB scope and no other builds or proof
runs in the checkout.

```sh
/usr/bin/time -f 'elapsed_seconds=%e exit=%x' -o target/g-run/g2/workspace.time \
  timeout --kill-after=10s 55m systemd-run --scope -q \
  -p MemoryMax=10G -p MemorySwapMax=0 \
  env CARGO_TARGET_DIR=/root/vlean/target CARGO_BUILD_JOBS=2 \
  RAYON_NUM_THREADS=8 RUST_TEST_THREADS=1 cargo test --release --workspace \
  >target/g-run/g2/workspace.log 2>&1
```

Across 52 targets, 513 passed, zero failed and two were ignored. The
four-proof K test and the external-input Link test both passed separately.
The circuit target passed 170 with one ignored, the Join target passed 21,
and the Link target passed 71 with one ignored. The selected Eq tree and
the production verify-and-resume workflow both passed. The final target
and timer reported

```text
   Doc-tests vlean_verify

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

elapsed_seconds=2719.51 exit=0
```


## Independent verification and G3 dispositions

The independent verification of aef7c59 accepted the G2 soundness argument
and requested changes to the check, attribution and test evidence. The
subsequent read-only removal review examined ece0041. [Independent
verification](g2-independent-verification.md). [Removal review](g3-support-removal.md).

| Finding | Resolution |
|---|---|
| C1, P1 | Decision 98 records the coordinator's 2026-11-21 removal for owner acknowledgment. G2 had retained support containment without a decision row. K and replay now omit it together. Carried-type traversal, slot scope and declaration AXSET accounting still apply. Rules §§4 and 10 give the catalog induction. Section 12 no longer assumes binding for internal structural support sets. |
| T1 | Three fresh witnesses reach K's named failure with every other relevant binding rebuilt. Each of the three individual one-line deletions was applied to a scratch copy and made its specific trace pass the production debugger. Every buildable judgment-boundary negative using the rejection helper now checks an AIR or bus as well as backend rejection. Outside this suite the older generic helper also serves negative smoke tests for Nat, strings, seals, primitives and other rule groups. Their acceptance of any debugger refusal supplies no single-deletion evidence for judgment constraints. |
| T2 | The frozen field-window test checks inventory. G2 had 734 equations and 1,001 ports across the touched AIRs. G3 has 734 and 992. Concrete rejected matrices give a residual at 733 of 734 equation indices and all 992 interaction indices. The remaining equation is identically zero. The linked table identifies each trace and distinguishes semantic fixtures, single-cell and targeted multi-cell changes, and source deletions. |
| P2 | Appendix A row 97 attributes the 224-AIR target to the implementation, pending confirmation by the owner. |
| W1 | 8636618 enforces one occurrence for every selected declaration slot. Different slots can export the same declaration core. The four-row PhaseA baseP control admits the identical axiom in two slots with separate ranks, exports each once, and passes replay and K's debugger. DESIGN and the hashing catalog state the per-slot rule and decision 54 still allows equal core values. |

[Per-constraint observations on concrete traces](g2-boundary-behavior.md). [Revised key inventories](../g3-keys.json).

| Single source mutation | Trace | Result and provenance |
|---|---|---|
| M1, remove positive export rank | `lvlleq_export_rank_must_be_positive`, rank-zero LvlLeq import re-exported | Unmodified K rejects on the strict comparison. Isolated G3 deletion accepts. |
| M2, remove owner-rank bound | `local_slot_rejected_with_zero_bounds`, import reaches a locally admitted slot with every recursive bound zero | Unmodified K rejects the owner comparison. Isolated G3 deletion accepts. |
| M3, remove recursive bound comparisons | `slot_in_carried_type_needs_strictly_prior_admission` | Independent G2 reviewer observed acceptance of the forbidden import after deletion. Comparisons retained. |
| M4, remove admitted-member mode lookups | `both_boundary_directions_exclude_block_admissions` and seal cases | Independent G2 reviewer observed the mixed-block negative tests fail after deletion. |
| M5, change fixed import occurrence multiplicity to variable | `rebuilt_openings`, unlisted assumption | Independent G2 reviewer observed the negative test fail after replacement. |
| M6, remove conditional-export support union | Conditional Check followed by infer-check | Intentionally accepted after decision 98. Link still has to discharge its premise in a proof from E. |
| M7, remove root loose-variable guard | `loose_check_import`, Check(bvar 0, Prop) | Unmodified K rejects the opening AIR equation. Isolated G3 deletion accepts. |
| M8, remove opening mode lookup | `rebuilt_openings`, mode | Independent G2 reviewer observed the negative test fail after deletion. |

The support removal changed K and L pins. J0 and J regenerated identically.
At 32 local domains the entire padded K trace fell from 830,528 to 207,976
cells. The 149,752 figure in the independent report is the G2 one-domain
control. Current fit and the four repeated K proofs are in DESIGN §10.21.
