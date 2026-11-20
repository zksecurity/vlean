# Independent review record: B5 closing changes

Reviewer: Claude Opus 5.5, started by the coordinator as a separate read-only agent with no access to the worker's conclusions. Commit reviewed: `e86e607` (changes since `368d125`). Date: 2026-11-20. The text below is the reviewer's report, unedited. File and line references are to the reviewed commit and to the pinned dependency sources.

---

I found no soundness defect in trusted code. All five properties in section 10.16 hold in the pinned sources, and the kernel floor is on every path that builds keys. The problems are in the documentation: two places claim more than the committed review records support, and some citations are incomplete. I did no builds or test runs.

## Soundness of trusted code

Nothing found.

**Section 10.16 against OpenVM `df4e8c5`** (shape AIR is `recursion/src/proof_shape/proof_shape/air.rs`):

| Property | Verdict | Basis |
|---|---|---|
| (a) Presence | Established by the cited constraints | Required AIRs: 330–333. Public-value count is sent only when present: 772–781. PV segment: `pvs/air.rs:83–113`. |
| (b) Public values | Established | `pvs/air.rs:115–148` sends two copies and one transcript receive with the same `local.value`. `transcript/air.rs:138–172` gives each position one observe send. |
| (c) Cached commitment | Established | The transcript receives (498–512), the PCS key (713–724) and the cached-commit send (728–740) use the same `localv.cached_commits[i]` columns. The global index counts caches of lower AIRs (356–363). |
| (d) Pre-hash | Established | 527–537 and 759–766 use the same slot on the same `is_last` row. The transcript starts at position 0 from a zero state (`transcript/air.rs:94–106`). Native order: stark-backend `verifier/mod.rs:129–130` observes the pre-hash, then the common main commit, and nothing before. |
| (e) Consistency | Established | `continuations/.../verifier/air.rs:105–111` sets the multiplicity factor to one when deferrals are disabled. 116–127 makes valid rows a prefix. 322–330 provides once per valid row. The join Key AIR (`vlean-join/src/air.rs:173–181`) and the demands (212–220, link `air.rs:192–200`) match. |

**Key authentication in section 10.11** uses only established or stated premises:
- The fixed child frame (per-AIR metadata, AIR count) is stated in the 10.16 preamble, citing `proof_shape/mod.rs:89–147`.
- "The parent's verifier uses its authenticated DAG" plus "the cached-commitment send authenticates the child's AIR 3 DAG cache" covers the DAG-to-commitment link.
- Commitment binding and the stock verifier's internal correctness are listed as premises in 10.17.

Still unstated: the child's trace-height constraints are enforced in-circuit only through the summary-row bound that the sub-circuit checks at construction (`recursion/src/system/mod.rs:576–602`). Child LogUp soundness needs this. 10.16's "within the backend's height bounds" can be read as the parent's bounds only.

**Kernel floor:**
- It is enforced at `vlean-link/src/lib.rs:93–99`, on the K `MultiStarkVerifyingKey` passed to `LinkProver::new`.
- Every key path goes through it:
  - `generate_keys` (`vlean-join/src/lib.rs:171`) is the only producer of `JoinKey`, since `build` is private.
  - `Verifier::local` (`vlean-verify/src/lib.rs:207`) and the planner (`pipeline.rs:183, 284, 313`, `publication.rs:147`) both reach it.
- No caller can get an L or J key over an unchecked K.
- It uses the same `SoundnessCalculator::calculate_from_vk` and the same `>= 100.0` threshold as the L, J0 and J checks, each on its own VK.
- The negative test (`vlean-link/src/tests.rs:15–24`) sets `pow_bits = 0` and checks the "kernel soundness" message. That reaches the floor because it is the first check.
- The requested `git diff` shows only `vlean-circuit/examples/inventory.rs`: no AIR, trace or parameter change. Under `docs/reports/`, only `b4-plan-init.json` changed (assessment text); no pin hex changed in DESIGN.md.

## Resolution not correct or incomplete

1. **Compression test** (`vlean-link/src/tests.rs:26–69`). It builds a witness with the stock `Poseidon2SubChip`, evaluates the DAG of `link.pk.per_air[17]`, and checks that all constraints are zero and that the single active interaction carries `input ‖ hash::compress(input)`.
   - It does not assert that AIR 17 is the provider on the bus vlean's P lookups use. The bus index is never compared.
   - It covers L only, not J0/J, and three inputs.
   - That is weaker than "the same function". Fix: assert `compression.bus_index` equals the compress bus in vlean's AIRs, and repeat the check on a join key.
2. **Presence citation, item 1.** Shape lines 369–372 let `sorted_idx` restart at 0 inside a proof, so the cited permutation does not by itself give one row per AIR. The starting-tidx chain does (445–457, 517–525), but it is cited only under item 3. Presence itself does not depend on this. Fix: add the chain lines to item 1.

The other robustness items in review section (c) are resolved as 10.17 claims:
- **Join weights** (`vlean-join/src/lib.rs:134–143`): exactly 1 outside AIRs 2–41, and exactly 0 for AIR 0 on `sub.next_bus_idx()`. That is the consistency bus (`lib.rs:60`).
  - The weight-zero exception is correct: stark-backend's `add_key_with_lookups` uses weight 0 (`interaction/mod.rs:120–122`).
  - It matches 10.10 (DESIGN.md:3754–3758).
  - It is consistent with the link, where AIR 0 is the stock `VerifierPvsAir` under `count_weight <= 1` (`vlean-link/src/lib.rs:167–173`).
- **L layout check:** `vlean-link/src/lib.rs:144–155`.
- **Conditional opening opt-in:** `root.rs:72–95`, with a test at 276–288. The `Assumptions` basis is refused unless it hashes to E.
- **root.rs comparison:** the removed check was a tautology, because `child_pin` derives the same pre-hashes locally (`trace.rs:120–126`).
- **10.10 index text** (DESIGN.md:3777–3781): now says the indices are unchecked field elements and the argument does not rely on them.

**Planner margin** (`select.rs:24`): `ceil(41·rows/10000)` capped at 1800, which is the stated `min(1800, ceil(0.0041 r))`. It gives 1796 ≥ 1794.28 at 437,979 rows and 11,280 MiB at 700,826, matching 10.15. Budgets above `/proc/meminfo` MemTotal are rejected for new plans (`select.rs:488`) and loaded plans (`pipeline.rs:345`). The limit is physical memory, not a cgroup limit, as 10.15 says.

**Workflow test:** fresh `create_dir` per process ID under the target directory. The planner is pinned through `/proc/<pid>/fd/N`; workers run from `/proc/<pid>/exe` (`main.rs:88–91`). The auxiliary proofs are made in memory and the verifier is a linked library. It is independent of shared state and of replaceable binaries.

**Failure diagnosis:**
- `units None` is supported: `plan.batches.get(i)` with join index 4 (`pipeline.rs:395`).
- 3f09b4b's check (`count_weight == 1` for AIR 0) would indeed have failed join key generation.
- The text says this cause is not identified ("Neither reproduction identifies…", "Worker stderr … unavailable").
- I could not determine whether the 4.242 s duration is long enough to reach `build`.

## Documentation overstates

1. DESIGN.md 10.17: "The subsequent source trace and pair review in 10.16 settle that interface point." The B5 pair reviews are not under `docs/reports/reviews/`, and no record shows that 9a1bede was re-read. My check confirms the binding, so the substance holds. Fix: say "address", or commit the pair-review record.
2. 10.17 does not say that 5a7186a, 872b196, 1485f03, 7de0d1f and 32d6b0e had no independent review. "A separate read of 3f09b4b covered … compression", yet the compression test arrived in 32d6b0e, after that read. Fix: list the post-`368d125` commits that only pair reviews covered, or none.
3. The "Acceptance" paragraph (410 tests, 548.06 s workflow) is not attributed to a person or commit and is not in any review record. Fix: name who ran it and at which commit.

The status paragraphs (DESIGN.md:3–6, ROADMAP.md:3–4), the B5 tick and the M2 row agree with the ticks. Steps 14, 17 and 18 are unticked, and "Full Init … remains open". The "After phase B" section labels its figures as estimates and the 700,826-row budgets as optimistic. Nothing there overstates.

## Minor

- The native `verify` takes the caller's transcript (`verifier/mod.rs:61`). The order matches the circuit only from a fresh transcript. This matters for completeness only.
- `validate`'s test covers only `u64::MAX`.
