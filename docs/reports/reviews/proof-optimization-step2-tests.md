# Empirical verification of the Phase D kernel circuit changes (398f744..e4aa96f)

Checkout: `/root/.t3/worktrees/vlean/verify-opt-step2` (detached at e4aa96f). The base (398f744) was extracted with `git archive` into `<scratchpad>/base` and built in a separate target directory, which has since been deleted. Nothing was committed. `crates/vlean-circuit/src/tests.rs` was restored. The only change left in the checkout is the untracked scratch probe `crates/vlean-circuit/src/tests/zz_verify_sweep.rs`. It is not registered in `tests.rs`, so it does not compile into the crate. A copy is at `<scratchpad>/zz_verify_sweep.rs`.

`<scratchpad>` = `/tmp/claude-0/-root--t3-worktrees-vlean-70a02c06-46ca70d0399e82c1/8822ffb4-450a-48b2-b347-1a48e025c113/scratchpad`

## Overall verdict

I found no soundness problem. Every claim I could check from code matched exactly: inventories, pins, security bits, public values, test counts, and proofs of 3679 and 3949. The mutation sweep found no cell that is constrained at the base but free in the new circuit on any active row. No negative test was removed or loosened. Every changed expectation is a mechanical consequence of the re-encoding.

| Item | Verdict |
|---|---|
| A. Changes to existing tests | **Pass.** Every change is mechanical. No negative case was removed or loosened (details below). |
| B. New tests | **Pass, with notes.** `binary_expression.rs`, `record_reuse.rs` (beta test) and `range12_provider…` run on real traces through the real debugger (`engine.debug`) and the bus/AIR oracles. `bounded_maximum.rs` and `rule_store_records_require_same_id_bus_gate_and_width` test at the gadget or Spec level. |
| C. Mutation sweep | **Pass.** There is no new free cell on any active row. The only new single-cell freedoms are benign (table below). |
| D. Differential on real data | **Pass.** 25 fixture batches plus 3679 give identical public values at base and new. 3679 and 3949 were proved and verified with production keys. The negative suites all pass at e4aa96f. |
| E. Keys, pins, limits | **Pass.** Regenerating from code reproduces `kernel-keys.json` byte for byte (all pins, bits, inventories and cached-row counts). 225 AIRs, 151 buses, max `count_weight` 1. J0 and J are unchanged by construction. |
| F. Workspace tests | **Pass.** 506 passed, 0 failed, 9 ignored: the claimed 7 plus my 2 `#[ignore]` scratch probes, which were registered at the time. Both production ignored tests pass. |

## Findings, ranked by severity

There are no Important findings and no new soundness issues. Observations, most notable first:

1. **[Note, test design] `binary_expression.rs` only applies `+1` mutations, and its `Expect` checks are "contains", not "exactly".** In the self-id case, setting `x = id` and rebuilding the split leaves Range12 imbalanced as intended. Expr is also imbalanced. That is acceptable because the intended reason is present. The cells it skips (binder `zero`/`inverse` on APP, and `inverse` on a closed body) are exactly the cells my sweep finds free, and they are benign. Coverage of `0` and large-value mutations comes from my sweep.
2. **[Note, test design] `bounded_maximum.rs` is gadget-level.** It evaluates the real symbolic DAG of a one-gadget probe `Spec` and models range-table membership with `accepts()`. It does not use the full trace or the real range AIR. It is sound as a gadget test. The full-trace checks come from `binary_expression.rs`, `range12_provider_rejects_changed_values_and_multiplicity` and my sweep.
3. **[Note] The group oracle in `tests/groups/quotient_string.rs:79-97` dedups store records by the id *value*, while the circuit dedups by symbolic expression (`air.rs:527-549`).** On pseudo-random rows these coincide. The oracle therefore cannot by itself detect the circuit failing to dedup, or wrongly deduping two different id expressions that happen to have equal values. This is low risk: `rule_store_records_require_same_id_bus_gate_and_width` tests the circuit's keying directly, and record reuse can only shrink the witness space (point 4).
4. **[Note, constraint observation] Record reuse cannot weaken soundness.** Reuse requires the same bus, normalized id, gate (not normalized) and width. Two lookups with payload columns P1 and P2 become one lookup with P1 = P2, which is a restriction of the old witness space. Store-id uniqueness matters only for completeness and equivalence, and D confirms equivalence on real data.
5. **[Note, constraint observation] Range12 is equivalent to the old encoding.** Old: `lo, hi, 16·hi ∈ [0,2^16)`, so `hi < 2^12`. New: `lo ∈ [0,2^16)`, `hi ∈ [0,2^12)`. The value `lo + 2^16·hi < 2^28 < p` in both. The Range12 AIR pins the table to 0..4095 with first-row 0, transition +1 and last-row 4095, and is a required AIR.
6. **[Note, constraint observation] Bounded `maximum` and `max_by` (`air.rs:618-636`) are correct when the operands are below 2^28.** The base two-branch gadget made the same assumption. Operand sources I spot-checked: NAT literal lengths (range-checked in expression-1), lbr/fvb/lpb attributes (range-checked by the store), and `body = pred(d.lbr)`. Product-step keeps the old form. A full audit of operand bounds belongs to the constraint reader.
7. **[Housekeeping] The checkout's `target/` is 8.7 GiB after the workspace test build, above the ~6 GiB guidance.** Disk free is now 9.9 GB. I did not delete it, because `cargo clean` was ruled out. `rm -rf /root/.t3/worktrees/vlean/verify-opt-step2/target` would reclaim it. The base build target in scratch (1.6 GiB) was deleted.

## A. Changes to existing tests

`git diff 398f744 e4aa96f -- crates`: no `#[test]` was removed and no negative case was removed. Each change:

| File | Change | Classification |
|---|---|---|
| `tests.rs:826` (check_lambda…) | missing-provider bus `Range` → `Range12` | Mechanical. A wrapped negative difference p−k has a canonical low limb and a high limb ≈ 0x77ff ≥ 4096. The old failure was `16·hi` on Range; it is now `hi` on Range12. |
| `judgment_boundary.rs:74,396,544,575` | `Failure::Bus(Range)` → `Range12` | Mechanical (same reason). |
| `judgment_boundary/direct.rs:241-286` | table bound 65536 → 4096; port value 48 (=16·3) → 3 | Mechanical. The acceptance at 2^28−1 and the rejection at 2^28 are both kept. |
| `natural_mutations.rs:222` | membership assertion extended to both tables | Equivalent, slightly stronger (now also checks Range12 values < 2^12). |
| `negative_nat_certificates.rs:125` | expected unbalanced set `{Range}` → `{Range12}` | Mechanical. It is still an exact set equality. |
| `nested.rs:363,497` | `Expect::Bus(Range)` → `Range12` | Mechanical. |
| `quotient.rs:458` | failing constraint index 48/36 → 41/32 | Mechanical renumbering. Fewer record lookups mean fewer boolean-count constraints ahead of the target. The assertion still requires exactly one failing constraint plus an Address imbalance. |
| `string.rs:847-890` | triples (lo, hi, 16hi) → separate lo (Range) and hi (Range12) lists | Equivalent. The legality predicate moved to `hi < 2^12`, and a new assertion that low limbs < 2^16 was added (stronger). |
| `groups.rs:1032,1054-1059,1099,1104-1105,1119` | interaction and constraint inventory pins | Mechanical. Each member drops k interactions and k constraints, consistent with k reused records (1 lookup + 1 boolean count constraint each): 71/30→65/24 (6), 118/77→99/58 (19), the string members 7/10/6/9/15/20. `literal-hash` and `literal-chunk` lose 54 and 62 interactions with constraints unchanged, i.e. one Range lookup per 28-bit check. |
| `groups/quotient_string.rs` | oracle: `range` emits 2 lookups; `record` dedups store buses | Mechanical, but see finding 3. |
| `judgment-field-probes.txt` | regenerated fingerprints | Mechanical. Constraint counts are unchanged for all judgment, opening and import/export AIRs. `group-admission` 316→314. Interaction counts fell (range lookups and records). Pins regenerated rather than derived independently, so they detect future drift but did not independently check this change. |
| `vlean-join/src/tests.rs:642-655,726` | RangeAir gets `bus`; required set includes RANGE12; pin source → `proof-optimization/kernel-keys.json` | Mechanical. I regenerated the json independently (E) and it matches. |
| `vlean-link/src/tests/audit.rs:334,396` | L AIR 19 constraints 100→101, total 2667→2668 | Mechanical. ProofShapeAir adds one presence equation per required child AIR, and Range12 is required. Reproduced by key regeneration: `L_inventory[19] = [57,78,101]`. |

**Removed or loosened negative cases: none.**

## B. New tests

- `binary_expression.rs::shared_binary_store_gadgets_reject_bad_cells_for_each_kind` uses real traces (`Step6String`: stringRightAlias, stringIota), `m.reject` / `reject_trace` (real `engine.debug`), and the bus/AIR oracles. It covers APP, LAM×{open, closed} and PI×{open, closed}. It does not cover FVAR, CONST or padding rows (my sweep covers them).
- `record_reuse.rs::beta_record_rejects_mutations_to_each_authenticated_field` uses a real trace and the real debugger, and expects a bus imbalance on Expr/ExprArray. Each record field is mutated; the reason is necessarily that bus, since the payload message changes.
- `record_reuse.rs::rule_store_records_require_same_id_bus_gate_and_width` is a structural Spec-level test of the cache key.
- `bounded_maximum.rs`: two gadget-level tests (finding 2) and `range12_provider_rejects_changed_values_and_multiplicity`, which uses the real trace and real debugger (value cells 0, 2, 8190 → range12 AIR; mult → Range12 bus).

## C. Mutation sweep

Method (`zz_verify_mutation_sweep`):
- For each chosen row and each column, set the cell to v+1, 0 and 2^30+7, skipping a value equal to v.
- A mutation counts as rejected if any constraint of that AIR fails on the windows (r−1, r) or (r, r+1), or if the signed bus-message multiset changes. This is the exact LogUp delta; honest traces are balanced.
- The checker was cross-validated against the real `engine.debug` debugger:
  - All 400 accepted mutations sampled (the cap) were also accepted by the debugger, at both revisions.
  - A deterministic sample of rejected mutations (every 7th column of the APP row) found no case where the probe rejected but the debugger accepted.
- Rows were taken from honest traces of the `BATCHES` fixtures plus `Step6String`:
  - expression-2: FVAR, CONST, APP, LAM-open, LAM-closed, PI-open, PI-closed and PAD. The same rows were used at base and new.
  - inst-app, red-app, red-beta: two active rows each plus a padding row where one exists.
  - Range tables: rows 0, 1, first used, h/2, h−2 and h−1.

Totals (accepted single-cell mutations per row; most are cells of other, gated-off kinds or of padding):

| Row | e4aa96f (156 cols) | 398f744 (248 cols) |
|---|---:|---:|
| APP | 87 | 163 |
| CONST | 60 | 144 |
| FVAR | 75 | 158 |
| LAM-open / LAM-closed | 85 / 85 | 161 / 162 |
| PI-open / PI-closed | 86 / 87 | 161 / 162 |
| PAD (valid=0) | 138 | 222 |
| inst-app, red-app, red-beta active rows | **0** | **0** |
| inst-app padding row | 64 of 66 | 86 of 88 |
| range16 and range12 value/mult cells, all sampled rows | **0** | **0** (range16) |

The accepted cells on the active kind's own path in expression-2 at e4aa96f are below. All other accepted cells belong to the gadgets of other kinds (gated by their own `g_k`) or to the shared composite block on FVAR and CONST rows (gate `binary` = 0).

| Kind | Col | Meaning | Mutation accepted | Free at base? | Assessment |
|---|---:|---|---|---|---|
| APP | 112 | `Inverse(kind−4)`, i.e. the APP is_zero inverse with diff = 0 | +1, big | yes (base col 112) | Benign: the standard is_zero inverse is free at diff 0. |
| LAM-* | 115 | `Inverse(kind−5)` | +1, big | yes (base 156) | Benign. |
| PI-* | 118 | `Inverse(kind−6)` | +1, big | yes (base 202) | Benign. |
| APP | 140, 141 | binder `Zero(b.lbr)` and `Inverse(b.lbr)` | +1, 0, big | n/a (base APP had no binder cells) | Benign. The is_zero is gated by `binder` = 0, and `decrement = binder·(1−zero)` is an ungated product, so it stays 0. |
| LAM-closed, PI-closed | 141 | binder `Inverse(b.lbr)` with b.lbr = 0 | +1, big | yes (base `pred` inverse, col 179) | Benign (is_zero at diff 0). |
| APP, LAM-open | 147, 151 | `choose` of the fvb and lpb maxima at a tie | 0 only (1→0) | Not as a single cell at base: the old branch products also had to change. The freedom exists at base with dependent cells recomputed. | Benign. At a tie, out = a = b either way, and the product column `choose·(a−b)` stays 0. |
| LAM-closed | 143 | `choose` of the lbr maximum at a tie | 0 only | as above | Benign. |
| PI-open / PI-closed | 143, 147, 151 | `choose` at ties | 0 only | as above | Benign. |

At base, the active kind's own path also had free cells: the Low/High split cells of the inactive branch of each two-branch maximum, for example APP base cols 137/138, 146/147 and 153/154. The new encoding removes those.

**No (kind, column) cell is free at e4aa96f where the base constrained it in a way that matters for soundness.**

Rule AIRs (inst-app 66, red-app 55 and red-beta 75 columns): every mutation of every column on active rows is rejected, at both revisions. Range12: every value or mult change on rows 0, 1, a used row, 2048, 4094 and 4095 is rejected. A changed value breaks the first/transition/last constraint, and a changed mult unbalances the Range12 bus. So no row can claim a value outside 0..4095, and multiplicities cannot be altered undetected by single-cell edits.

Full lists: `<scratchpad>/accepted-new.tsv`, `<scratchpad>/accepted-base.tsv`. Raw logs: `<scratchpad>/sweep-new.txt`, `<scratchpad>/sweep-base.txt`.

## D. Differential on real data

- `zz_verify_public_values` covers 23 `BATCHES` (PhaseA, PhaseA with imports, InitSelected, ExistsTrueLeft, EtaDomain, the inductive batches, nested iota, literals and the rest), plus `Step6String` (all exports) and `NestedAdmission` (all roots). Each was built honestly and run through the real debugger at both revisions. **The import-chain and export-root public values are identical on all 25** (`<scratchpad>/pv-base.txt`, `<scratchpad>/pv-new.txt`).
- 3679.bin with `--example replay` (debugger) at base and new gives identical results: imports `34b85842…9bf5`, exports `61adf996…223c`. Both match `kernel-public-values.tsv`.
- `census_prove` with production app(24) (MemoryMax 8 GiB): the proof checks its commitments against `vlean_refcheck` replay.

  | Certificate | Rules | Padded cells | Result |
  |---|---:|---:|---|
  | 3679 | 76,950 | 21,585,428 (matches report) | proved and verified |
  | 3949 | 543,260 | 88,126,700 (matches report) | proved and verified |

- The negative corpora (nested, quotient, string, natural mutations, negative nat certificates, judgment boundary, adversarial, groups) all pass at e4aa96f within the workspace run. Every changed expected-reason is the mechanical Range → Range12 move (A), so each rejection keeps its reason class. I did not rerun the whole negative corpus at base separately. Those tests passed at base per the engineer and the diff shows only mechanical changes.

## E. Keys, pins, limits

- `cargo run --release -p vlean-join --example keys`, regenerated from code, is **identical** as JSON to `docs/reports/proof-optimization/kernel-keys.json`:
  - Pins match for K, L, J0 and J.
  - Bits:

    | Key | Bits |
    |---|---:|
    | K | 100.08983133 |
    | L | 100.01172019 |
    | J0, J | 100.10797271 |

  - Cached rows: K **126,993**, L 25,168, J0 22,378, J 22,344.
  - K totals: 22,495 columns / 9,206 slots / 10,268 constraints, with per-AIR maxima 646 / 643 / 644.
  - L totals: 1,992 / 637 / 2,668, with AIR 19 at [57, 78, 101].
- Security bits: K is limited by WHIR, which depends on the parameters (app(24), stacked height) rather than the circuit. The total being unchanged from G3 is therefore expected. LogUp for K is 102.72 bits.
- J0 and J pins being unchanged is not only plausible but structural: `vlean_join::generate_keys()` takes no kernel or link input, and the kernel and link pins travel as checked metadata (`vlean-join/src/lib.rs:260-285`). The pin changes are confined to K and L.
- Inventory probe: 225 AIRs (base 224), 151 distinct buses (base 150), max interactions per AIR 643 (base 948), max width 646 (base 868), max message length 50, max constraint degree 3, max `count_weight` 1 (the DESIGN §10.2 condition).
  - 225 ≤ 256, the recursion verifier's child-AIR limit.
  - L is within the leaf preset: 47 ≤ 50 AIRs, 1,992 ≤ 2,000 columns, AIR 19 has 78 ≤ 100 interactions and 101 ≤ 1,000 constraints.
  - L and J constructed successfully, which exercises VerifierSubCircuit's height-bound assertion.
- Not checked: the SHA-256 values of the serialized `.pk`/`.vk` files in `kernel-key-files.json`. I did not find a generator for the files in the time available. The identical pins make a mismatch unlikely.

## F. Tests

- `cargo test --locked --release --workspace` (CARGO_BUILD_JOBS=8): 53 targets, **506 passed, 0 failed, 9 ignored**. That is the claimed 7 plus my two `#[ignore]` scratch probes, which were registered at the time. Log: `<scratchpad>/workspace-tests.txt`.
- `vlean-circuit judgment_piece_proof --ignored` (production K proofs) passed (38 s).
- `vlean-plan --test workflow judgment_split_e2e --ignored` (production split K, Link, Join and Rearrange) passed (136 s). It writes `target/g-run/g3` inside the checkout.
- No timings are claimed: the machine was shared.

## Scratch probe files

- `<scratchpad>/zz_verify_sweep.rs` (copy). Also untracked in the checkout at `crates/vlean-circuit/src/tests/zz_verify_sweep.rs`, not registered in `tests.rs`. To run it, add `mod zz_verify_sweep;` to `crates/vlean-circuit/src/tests.rs`, then run `cargo test --release -p vlean-circuit --lib zz_verify_ -- --ignored --nocapture`. It contains:
  - `zz_verify_mutation_sweep`: the single-cell sweep with a debugger cross-check.
  - `zz_verify_public_values`: fixture public values and the K inventory, max `count_weight` and limits.
- The same file compiles unchanged at 398f744. To make it permanent, turn the sweep into an assertion against an allowlist of the benign cells in the table above (kind-selector inverses, binder zero/inverse when gated off or at diff 0, `choose` at ties).

## What I did not check

- The constraint-by-constraint reading, including a full audit that every `maximum` and `max_by` operand is below 2^28 (left to the second reviewer; spot checks only).
- Multi-cell or coordinated mutations. The sweep is single-cell, so freedoms like "choose at a tie together with its product" appear only partly. Range12 multiplicity was tested by single-cell edits only, not by balanced multi-row reshuffles, which LogUp would reject anyway.
- Rows of expression-2 from 3679 itself: the sweep used fixture rows, and 3679 was only replayed and proved.
- The serialized key file SHA-256 values.
- The negative suites rerun at base: inferred from the diff being mechanical.
- Disk: the checkout `target/` is 8.7 GiB, over the guidance.
