# G5 independent review dispositions

The archived review covers e5f66f1. Its conclusion was that it found no
soundness issue. The following changes address its coverage and documentation
findings.

| Finding | Change |
|---|---|
| T1 | Run each opening AIR from the production key on a concrete row. For each of the six compression steps, take the prefix from one consistent chain and the suffix from another. Check every active Compress request against the compression function. The changed step must be the sole invalid request. Repeat for all five kinds in both directions. |
| T2 | Supply an expression record with a different constructor to each of the eleven open-expression AIRs. Check the resulting equation residual. For CONST and PROJ, compare the address packet to a fixed record. Repeat for the CONST level-list packet. |
| T3 | Compare a valid exports row followed by padding with two valid exports rows carrying different modes. Evaluate the first transition in the registered exports AIR with the same empty export root. |
| T4 | For both LvlLeq directions and each offset, check the issued range requests at 2²⁸−1 and 2²⁸ against the range16 table. |
| Parity harness | Section 10.21 now distinguishes circuit evidence from certificate-width and witness-construction refusals. The G5 tests submit rows directly to the registered equation and interaction programs. |
| D1, D6 | Restored decision 56 verbatim from the parent of 0159439. Coordinator row 100 records the supersession. User row 92 matches the parent of 1f11523. The Appendix A diff from 3c49b83 contains only additions for User rows. All 42 pre-existing rows whose source starts with User match (see the G6 verification audit). Section 7.3 matches byte for byte. |
| D2 | Section 12 item 7 now describes the support inclusion derived from the catalog and the discharge of conditional assumptions. |
| D3, D4 | The vector README specifies the open fvar input and judgment inputs and outputs. The hashing document gives the current totals. The independent Python implementation checked 86 cases and 164 output fields with zero mismatches. |
| D5 | Section 8.11 describes the accumulator through invalid rows. Section 10.2 gives the G2 inventory of 224 AIRs. |

The negative tests evaluate the registered K programs on row-local fixtures.
For the deletion controls they omit one interaction or equation in a
test-local copy of that program. The production AIR and keys are shared with
the existing suite. The fixtures isolate the dependency so a failure elsewhere
in the certificate intake cannot pass the negative test.

The scoped block-stage review traced every path from a block-stage constant
provider to a positive-rank member slot or a seal. An unused helper can appear
in mode 1. Any publication must still meet its completion premises. In
particular, an adm-family-type row over an imported IND slot needs BlockDone.
The added full-trace negative places that stage in a batch with a LvlLeq
opening. It checks the completion bus separately from the batch-mode bus.
The scoped report's claim about removing all judgment openings requires a
qualification: consumers can rely on those imported judgments. The conclusion
about inert block helpers follows from the provider analysis without removing
the judgment openings.

## Circuit test results

The focused release run of the test code at 7e36d89 passed 47 circuit tests and 31 replay
tests. One circuit test was ignored. The five new direct tests passed,
including the full mode-1 trace with an unsealed family stage. Its debugger
also reports an unsatisfied stage equation. The test checks the missing
BlockDone packet and the balanced BatchMode bus. An imported member fixes
last to zero, so the positive admission span cannot hold in this fixture.

For each row-local mutation the test first selected the equation or port
using an independent probe. The registered relation rejected the negative.
Omitting that relation in a test-local copy removed its residual. The cases
covered 60 opening compression ports, 11 constructor equations, two address
lookups, one level-list lookup, the exports transition equation and four
offset range ports. The lookup tests also evaluated every row polynomial.
These are scoped checks of the named relation. The full debugger coverage
comes from the separate trace fixtures.

The parity run logged 28 debugger refusals and 26 witness-builder refusals.
The latter comprised 11 import-core mismatches, four open declaration
expressions, three nested-template digest cases, two digest-rule cases, one
red-iota-k declaration expression, a nonzero offset on an expression
judgment, a noncanonical limb, a loose bound variable, a missing slot
opening and an incomplete block. It logged no separate width refusal.
T1 reaches the core computation directly and T4 reaches the offset range
requests. Section 10.21 qualifies the evidence for the other intake cases.

The production pin check regenerated the K, Link, base Join and recursive
Join pins. It passed against the archived key record with SHA-256
fc60b3dc78bb52e2fa462002f9fa007c552dc4dbe05470c1fe0781637c8ea8df.
Commands, test totals and host loads appear in the
[regression receipt](../recorder-search/regression.txt).

Seven isolated mutation runs used the concrete-row test binary from a
separate copy of b9b1f11. The registered programs were generated normally.
The test evaluator then suppressed the independently selected relation
before checking the negative row. Each command selected one test and
returned Cargo exit 101 with one behavioural test failure. The production
constraint and key generators were identical across these runs.

| Negative | Suppressed relation | Result |
|---|---|---|
| T1 opening hash steps | selected Compress request | no invalid compression remained, assertion failed |
| T2 open-hash kind | selected equation | invalid row satisfied the remaining equations, assertion failed |
| T2 owner address | selected Address request | no bad address remained in the requested packet list, assertion failed |
| T2 level list | selected LevelsHash request | no bad list remained in the requested packet list, assertion failed |
| T3 two valid exports | selected transition equation | invalid row satisfied the remaining equations, assertion failed |
| T4 level offset | selected Range request | out-of-range packet disappeared, assertion failed |
| G4 F2 open-expression bound | selected Range request | out-of-range packet disappeared, assertion failed |

The tests that pass on the original programs select their targets with
independent probes. Removing the sole known failing relation is a consistency
check. Each mutation above also executed the corresponding rejection
assertion on the modified equation or interaction list. Host loads at the
start and end were 1.93/2.29/2.25 and 1.93/2.24/2.24.
