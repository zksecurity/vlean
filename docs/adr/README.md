# Architecture decision records

Code in `crates/` carries no comments (`scripts/check-comments.py` enforces this with a ratchet). A non-obvious decision is recorded here instead, one decision per file, numbered in the order it was recorded:

```
# <decision as a short statement>

Status: Accepted | Superseded by NNNN

## Context
## Decision
## Consequences
## Code
- `path` `symbol`
```

`DESIGN.md` and `docs/rules.md` remain the specification; an ADR records a decision those documents do not state.

## Index

- [0001](0001-bus-1-reserved-for-poseidon2.md) Bus index 1 is reserved for the Poseidon2 permutation bus
- [0002](0002-cold-path-level-groups.md) Positional level renaming and is_geq are cold-path selector groups
- [0003](0003-hash-witness-roots.md) Hash witness roots cover every digest an AIR may request
- [0004](0004-interface-root-per-admission-rank.md) Each public inductive admission rank has exactly one interface root
- [0005](0005-private-flag-propagation.md) The expression store's private flag propagates through every child
- [0006](0006-record-lookup-dedup.md) One store record per (bus, id, gate) within an AIR
- [0007](0007-reserved-name-first-limb-selection.md) Pinned names and addresses are matched by first-limb selection and full comparison
- [0008](0008-benign-unconstrained-witness-cells.md) Some witness cells are intentionally free, and mutation sweeps enumerate them
- [0009](0009-compression-lookup-feed-forward-shape.md) Every compression lookup must bind its digest through the feed-forward message shape
- [0010](0010-constraint-inventory-fingerprints.md) Constraint deletions are detected by per-member inventories and evaluation fingerprints, not by the verifying key alone
- [0011](0011-interface-fold-member-binding.md) The inductive interface fold is bound to the block's members by buses
- [0012](0012-isolated-mutation-attribution.md) Circuit rejection tests isolate each mutation so the rejection is attributable to the targeted check
- [0013](0013-per-piece-peak-memory-measurement.md) Judgment boundary pieces measure peak memory by resetting VmHWM between proofs
- [0014](0014-private-family-visibility-checks.md) Private auxiliary families are kept out of public reasoning by dedicated visibility lookups
- [0015](0015-recursor-universe-kernel-verdicts.md) Generated recursor checks reproduce Lean's rejection of inequivalent instantiated universes
- [0016](0016-circuit-rejection-test-harness.md) Rejection tests drive the AIRs and the prover directly, not only through the honest witness builder
- [0017](0017-nat-guard-stand-in-certificates.md) Evaluation-guard attacks are built by recording against opaque stand-ins and swapping in the genuine leaf
- [0018](0018-nested-private-block-must-be-fresh.md) A nested admission's private block must be a fresh private family, not an existing ordinary family
- [0019](0019-single-cell-mutation-sweep.md) Guard rules are checked by a single-cell mutation sweep that forbids changing a provided fact
- [0020](0020-admission-batch-state.md) A recording batch pins the kernel arena and installs native members last
- [0021](0021-certificate-materialization-boundary.md) Materialization binds a frozen import boundary and fails closed
- [0022](0022-check-all-continues-past-failures.md) Native surveys add failed declarations so dependents are still checked
- [0023](0023-equality-emission-order.md) Equality emission mirrors the kernel's comparison order step by step
- [0024](0024-fork-shared-intern-index.md) Intern indexes split into a frozen input table and a per-worker scratch table
- [0025](0025-fragment-observation-scope.md) Fragment observations cover the whole native attempt and exclude recorder search
- [0026](0026-lenient-export-term-syntax.md) Lenient fixtures are written in a small Lean-like term syntax
- [0027](0027-lenient-switch-catalogue.md) Each lenient switch names exactly one kernel check or one recorder refusal
- [0028](0028-port-function-correspondence.md) Each ported function keeps a recorded mapping to its C++ original
- [0029](0029-port-representation-invariants.md) The port's arena representation keeps the kernel's observable behaviour
- [0030](0030-recorder-count-mode.md) Counting an admission keeps the search but discards row bodies
- [0031](0031-recorder-transactions.md) Recorder state is journaled in nested transactions; kernel state is not
- [0032](0032-rerecord-fixtures-slot-alignment.md) Re-recorded fixtures name unaligned slots from a fresh recording
- [0033](0033-strict-defeq-facts.md) `DefEq` facts carry a strictness flag for the kernel's eager-reduction mode
- [0034](0034-typed-fvar-identity.md) Recorded free variables keep kernel identity and are never guessed
- [0035](0035-refcheck-cut-observation.md) Cut observation is a passive side channel of ordinary replay
- [0036](0036-refcheck-duplicate-axiom-set-ids.md) Axiom-set unions deduplicate by digest and prefer an opened id
- [0037](0037-refcheck-judgment-operand-availability.md) Judgment operands are authenticated per occurrence and per rank
- [0038](0038-refcheck-replay-order.md) Reference replay indexes claims first and validates every claim later
- [0039](0039-refcheck-structural-well-foundedness.md) Structural premises are well-founded by a designated decreasing input
- [0040](0040-cut-search-heuristics.md) Judgment cuts are searched with cheap, conservative heuristics and accepted only on exact cost
- [0041](0041-declaration-failure-classification.md) Only reproducible kernel or budget refusals count as declaration failures
- [0042](0042-ordered-selection-and-packing.md) Selection replays in export order and withholds units until their admission succeeds
- [0043](0043-piece-link-refinement.md) Staged piece pruning keeps the original base, and judgment entries are transient
- [0044](0044-pipeline-worker-scopes.md) Proof and planning workers run in bounded scopes with crash-safe, lock-guarded state
- [0045](0045-planner-process-model.md) The planner forks copy-on-write workers from a single-threaded supervisor
- [0046](0046-speculative-worker-scheduling.md) Speculative selection work is reserved, discarded and reclaimed against measured memory
- [0047](0047-verifier-export-reader.md) The verifier's export reader is lazy, tolerates missing proofs, and checks member addresses independently
- [0048](0048-verifier-policy-api.md) The verifier policy API lets the consumer choose root, theorem, trust and names
- [0049](0049-wire-reader-input-handling.md) Wire inputs are checked as regular files and proof lines are streamed
- [0050](0050-cli-preflight-before-expensive-work.md) The CLI checks its environment before expensive work and keeps startup failures distinct
- [0051](0051-parallel-planning-worker-runs-on-main-thread.md) Parallel planning workers run on the process main thread
- [0052](0052-spike-toy-kernel-and-aggregation.md) The stack spike's toy kernel and native root check
- [0053](0053-trace-generation-evaluates-verifying-key-interactions.md) Trace generation derives bus multiplicities from the verifying key's own interactions
- [0054](0054-export-intake-on-raw-json.md) Export intake validates the raw JSON before typed deserialization can erase or normalize it
- [0055](0055-importer-memo-and-temporary-block-addresses.md) The importer memoises digests and axiom sets per context and rolls back a refused inductive block completely
- [0056](0056-join-producer-child-checks.md) The join producer verifies child proofs before indexing them and caches child pins only from its own key
