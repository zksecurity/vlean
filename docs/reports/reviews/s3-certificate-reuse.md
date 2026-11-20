# Independent review of S3 (`5ebea3f..a4cd179`): certificate-wide reuse and measured batch refill

## Verdict

S3 does not let an invalid statement be accepted. In `5ebea3f..a4cd179` no non-test line changed in `crates/vlean-circuit`, `crates/vlean-link`, `crates/vlean-join`, `crates/vlean-verify`, `crates/vlean-refcheck` or `crates/vlean-cert`. The only changes in those crates are two test files, and the committed K, L, J0 and J pins match the S2 record value for value. The new reuse lives entirely in the recorder `crates/vlean-trace`. The recorder only picks which valid derivation to emit, so a recorder bug can cost completeness (K or reference replay rejects a batch) but cannot make K accept something it rejects.

I tested the underlying claim against the catalogue: "a conclusion tuple derived for declaration A is a valid premise for declaration B". I found no judgment or structural conclusion whose truth depends on state outside its tuple:

- **Universe parameters** are positional and universally quantified.
- **Free variables** carry their level and type in the node.
- **Constant use** is ordered by admission rank in the tuple.
- **Check and Infer** are separate buses, and DefEq is ordered.

The parameter range check, `lpb <= u`, is a condition on the admitted declaration's own stored `t` and `v` (`docs/rules.md:1460`, `docs/rules.md:1465`). It does not depend on where a premise came from. One informal argument in `docs/rules.md:893-894` is stated too narrowly for that case (finding 5). That gap predates S3 and is not a soundness bug.

All findings below are documentation, test-gap or performance items. None is a soundness or completeness defect.

## Findings (most severe first)

### 1. Documentation: the full-Init eligibility and the 169-batch projection rest on a recorder that predates the review fixes, and DESIGN.md does not say so

- **Where:** `DESIGN.md:5649-5660`, `ROADMAP.md:500-505`. Evidence in `docs/reports/certificate-reuse/full-estimate.json` (`binaries.base_scan.implementation = f62ed46`, `retained_passes.final-base-ok.records = 8142`, `complete = False`).
- **Observed:** The scan that classified 58,547 units (54,474 ok, 4,073 capped) ran at `f62ed46`. The two review fixes came later in `6aae57c`:
  - insert a provider only after its row is appended (`emission/mod.rs`);
  - reuse a binder-opening local across scopes (`emission/fvars.rs`).
  
  Both can change row counts, so they can change which units hit the 32,768 live-row cap. Only 8,142 of the 54,474 successes were reconfirmed on `6aae57c` before the stop. The report says this (`docs/reports/certificate-reuse.md:144`). DESIGN.md 10.20 and ROADMAP do not, and they present 37,664 declarations as the strict eligibility without qualification. The 169 batches, 36.13 M rows and 8.79 h are labelled as projections in DESIGN.md ("Projecting the verified 12-batch refill"), ROADMAP ("projection") and the report table ("projected from measured refill"). That labelling is correct.
- **Fix:** In DESIGN.md 10.20 and ROADMAP, state that the eligibility comes from the `f62ed46` scan and that 8,142 of 54,474 successes were reconfirmed on the closing recorder.

### 2. Documentation: the rule-family savings table puts 21 certificates in "before" and 17 in "after"

- **Where:** `docs/reports/certificate-reuse.md:46-53` and the sentence before it ("979,774 of the 1,470,922 saved rows (66.6%)").
- **Observed:** I recomputed the "Rows in 20 S2 batches" column from `packed-before-by-rule.ndjson.gz` and from `baseline-by-rule.ndjson.gz` (the S2 `theorems-final` entries). Both give the following for the 20 batches:

  | Family | Committed records | Report |
  |---|---:|---:|
  | `inst-*` | 2,584,852 | 2,586,192 |
  | `linst*` | 145,944 | 146,397 |
  | `red-*` | 478,953 | 478,973 |
  | typing | 310,563 | 311,201 |
  | `abs-*` | 264,597 | 266,224 |
  | `defeq-*` | 85,283 | 85,302 |

  Every difference (1,340, 453, 20, 638, 1,627, 19) equals that family's rows in the separate first-35 certificate (6,229 rows) in the same file. So the "before" column counts 21 certificates. The "after" column matches the 17 S3 certificates exactly. On matched sets, instantiation saves 977,981 of 1,470,922 rows (66.5%), not 979,774 (66.6%). Each "Rows saved" entry is overstated by the first-35 amount. The 4,084,892 and 2,613,970 row totals are correct.
- **Fix:** Recompute the before column over the 20 batches only and correct the 66.6% sentence.

### 3. Documentation: the 17-batch root's rejected mismatched opening has no committed record

- **Where:** `DESIGN.md:5608` ("It rejected the mismatched theorem opening"), `docs/reports/certificate-reuse.md:102`.
- **Observed:** `docs/reports/certificate-reuse/strict-proof.json` has `theorem_checks` for the three accepted openings and no `negative_test` key. The 12-batch record `refilled-strict-proof.json` does have one: `{"policy_theorem": "Int.mul_add", "opening_theorem": "Nat.add_assoc", "rejection": "theorem address"}`.
- **Fix:** Commit the negative-opening result for the 17-batch root, or limit the claim to the 12-batch root.

### 4. Documentation: "both timing out at 1,200 s" is not supported by the cited evidence

- **Where:** `docs/reports/certificate-reuse.md:78`.
- **Observed:** In `blocker-timings.tsv`:
  - unit 3681's "before" row is `resource-limit` with `before_limit = 300`;
  - unit 3564's "before" row is a success after 1,459.47 s of emission.
  
  `docs/reports/raised-cap-retry.md:80,88` records both units at "wall-seconds at 300". None of the committed records shows a 1,200 s timeout for either unit.
- **Fix:** Cite the run that hit 1,200 s, or remove the clause.

### 5. Documentation (argument gap that predates S3): the `check-sort` soundness note does not cover premises with a larger `lpb`

- **Where:** `docs/rules.md:893-894` ("admission requires `lpb <= u` for whole declarations, which bounds every level in them").
- **Observed:** This answers question A3's parameter example. Admission bounds `lpb` of the admitted `t` and `v` only (`docs/rules.md:1460,1465`). A premise such as `Check(v, V)` with `DefEq(V, t)` can mention parameter index 3 inside a declaration with `u = 2`. Nothing in K prevents this, before or after S3. The result is still sound: substitute `zero` for every parameter at index `u` or above. That leaves `v` and `t` unchanged and preserves every judgment (the `instL` lemma). But the stated argument ("bounds every level in them") is false for such premises.

  An honest S3 recorder does not create this case. Positional identity ties a reused tuple to a consumer term that already has `lpb <= u`. Also, the native port is re-run for typing shortcuts (`crates/vlean-trace/src/emission/providers.rs:153`). But a malicious prover always could.
- **Fix:** Rewrite the note to say: judgments are valid for any parameter count at least their own `lpb`, and the admission conclusion follows by instantiating parameters at index `u` or above with `zero`.

### 6. Test gap: no test for the cross-hook typing and equality shortcuts

- **Where:** `crates/vlean-trace/src/emission/providers.rs:111-160` (`prior_equality`, `prior_typing`).
- **Observed:** Of the 13 new tests (10 in `vlean-trace`, 3 in `vlean-plan`), none exercises either function. In particular, nothing tests the case the code comment names: a temporary family environment or reduction option changes the native answer, so `prior_typing` must miss and fall back to `infer_recorded`. A positional DefEq hit across scopes is also untested. A regression here would cost completeness (caught by replay), not soundness.
- **Fix:** Add a unit test with two admissions sharing a `Check` subject whose native type differs, asserting the second records its own row. Add one where a DefEq hit crosses two scopes and replay passes.

### 7. Test gap: the S3 cross-admission must-reject test does not check why it fails

- **Where:** `crates/vlean-trace/src/emission/providers.rs:262-270`.
- **Observed:** The test sets the second `adm-axiom`'s `premise_0_rank` to the row's own rank, then asserts only `vlean_refcheck::check(&cert).is_err()`. Any other replay failure would also pass. The eta tests, by contrast, check the exact message (`crates/vlean-refcheck/tests/replay.rs:366-406`, `crates/vlean-circuit/src/tests/proving.rs:621-648`). The rank mutation should fail on both strict ordering and the missing lookup.
- **Fix:** Assert on the expected message, as the eta tests do.

### 8. Test gap: the intervening invalid declaration probably adds no new provider, so it does not exercise provider rollback

- **Where:** `crates/vlean-trace/src/emission/providers.rs:339-358`.
- **Observed:** `A : Sort 0`, `bad : Sort 0 := Sort 0` (a theorem) and `B : Sort 0` all need the same `Check(Sort 0, Sort 1)`, which A already provided. `bad` fails on the proposition requirement. Its successful sub-derivations are, as far as I can tell, all hits on A's providers. So `materialize == before` would hold even if a failed admission's providers were not rolled back. The mechanism itself is covered by `committed_child_provider_is_removed_with_its_parent` (`providers.rs:273-299`), and the code is correct (finding-free; see A5 below).
- **Fix:** Use a failing declaration that first derives a new fact (for example, a well-typed value of the wrong type), and assert that `B`'s certificate contains its own provider for that fact.

### 9. Performance (unverified): each typing shortcut re-runs native inference in a fresh checker with empty caches

- **Where:** `crates/vlean-trace/src/emission/providers.rs:153`, `crates/vlean-trace/src/tc.rs:236-241`.
- **Observed:** Every candidate hit on an `App`/`Lam`/`Pi`/`Let`/`Proj` subject calls `tc.oracle(|tc| tc.infer_type_core(e, infer_only))`. `oracle` builds `TypeChecker::new(self.env, self.opts)` with no inference or whnf caches. This keeps the native port authoritative, which is right. But it can redo whole sub-inferences once per shortcut. It is a plausible contributor to the open item that nine of the ten largest units emit more slowly (`docs/reports/certificate-reuse.md:156`). I did not measure it.
- **Fix:** Profile the open item with shortcuts disabled. Consider letting the oracle reuse the deciding port's inference cache in read-only mode.

### 10. Documentation (minor): ROADMAP and DESIGN.md disagree on `Materializer::slot`

- **Where:** `ROADMAP.md:619` ("Optimize … the scan of rule rows per slot in `Materializer::slot`") vs. DESIGN.md section 11.3 as edited ("The historical `Materializer::slot` scanned … Section 11.17 records the subsequent slot index").
- **Fix:** Drop the slot-scan item from ROADMAP if the slot index is in place.

## What I checked and found correct

### A1. No change to the circuit, link, join or verifier

- `git diff --stat 5ebea3f..a4cd179` touches only `crates/vlean-circuit/src/tests/proving.rs` in the circuit crate. That module is `#[cfg(test)]` (`crates/vlean-circuit/src/lib.rs:15-16`). The change replaces provider removal with a premise-rank mutation in the eta negative test and still expects `LookupSum`.
- No files changed in `vlean-link`, `vlean-join`, `vlean-verify`, `vlean-cert` (schema), `vlean-hash`, `docs/rules.md` or `docs/hashing.md`.
- `Cargo.lock` adds only `indexmap` to `vlean-trace`.
- `tc.rs:236` changes only visibility (`oracle` becomes `pub(crate)`).
- `docs/reports/certificate-reuse/key-pins.json` equals `docs/reports/greedy-init-s2/key-pins.json` in all eight K, L, J0 and J vectors.

### A2. Reference checker

- Only `crates/vlean-refcheck/tests/replay.rs` changed. No check was relaxed.
- The new eta test isolates the domain lookup by moving `premise_2_rank` to `rank - 1`. Because conclusions are now unique, nothing provides DefEq(a, b) at `rank - 1`, and the ordering stays strict, so the expected message pins the intended cause. The test also removes the shared provider and asserts exactly one row was removed.

### A3. Catalogue context dependence

- **Level parameters.** `Identities::id` maps `Param(n)` to its position in the field's scope (`emission/identity.rs:129-133`). Per-field source scopes are covered by `source_and_target_translate_parameters_independently`. Reordering changes tuples and renaming preserves them, consistent with K's positional `lpb` and `LInst`.
- **Free variables.** Ambient and telescope locals keep their kernel handle in the identity (`Node::FVar(raw, level, ty)`, `identity.rs:91-101`). Only recorder-private opening witnesses are merged by (level, carried type) (`Node::Opening`). A witness is shared only after `validate_local_type` checks `fvb(ty) <= d`, with `d` the maximum `fvb` over all subjects including carried types (`emission/fvars.rs:150-185`, `fvb` at 16-77). K checks `d >= fvb` on each opening row (DESIGN.md section 8.5), so freshness holds row by row whatever the recorder shares. Local mappings cannot be reassigned (`fvars.rs:111-119`), so the cached identities cannot go stale.
- **Environment prefix.** Constant use is checked through constant facts at admission ranks. The consumer's rank is `max(premise ranks, floor) + 1` (`emission/mod.rs:236-249`), and a reused provider brings its actual rank. Every rank-equality check in reference replay (`ranked.rs:902,1050`, `ranked/projection.rs:51`, `ranked/nested/recursor.rs:69,76,110`) concerns constant facts (`ConstType`, `ConstValue`, `IndData`, `CtorData`, `RecK`). Those come from admission or publication rows, which are excluded from sharing.
- **Operation mode.** Check and Infer use separate buses. `defeq-eta` and the other DefEq rows project ordered `(a, b)` / `(a, f)`. Delta permission and pending refusals affect only which positive `Red` facts the recorder emits, not whether they are true. The native port stays authoritative: the recorder reconstructs inside `oracle` after the port decides (`tc.rs:703-715`).

### A4. The 31 exclusions

- The list in `every_catalogue_rule_has_a_provider_policy` (`providers.rs:447-500`) matches the report's table. It covers digests, admissions, family and nested stages, publications, spans, specification chains and quotients: every row that publishes a slot, interval or fixed-rank chain.
- Excluding is always safe for soundness (it only costs sharing).
- Shared rules that carry rank-like or digest fields put those fields in the key: `NestedRecType` and `NestedRecRule` include `private_rank`, `BlockType` includes the full `specs` digests (a finer key than K's root), and `NestedVisit` applies the original-member mask that K and replay use (`providers.rs:21-27`).
- A key that is too coarse could only make K or replay reject a batch. Exercised rules replay successfully. Rules with no fixture carry residual completeness risk only.

### A5. Rollback

- Provider, identity and typed-subject indices are append-only `IndexMap` and `IndexSet` structures, truncated to the checkpoint lengths (`providers.rs:68-76`, `identity.rs:52-60`, `rollback.rs:37-50,122-127`).
- `insert` is reached only on a miss and only after the row is appended (`mod.rs:276-294`). A hit at the live-row cap returns before the cap check and appends nothing.
- A committed child keeps its undo records until the outermost commit (`rollback.rs:53-63`), so a later parent rollback removes them (test at `providers.rs:273-299`).
- Each planner emission builds a fresh `Batch` and rolls the arena back (`certificate.rs:1630-1659`). Bisected-away work therefore cannot leak into another certificate.

### B6. Planner refill keeps every old guarantee

- Strict exclusion and dependency closure in `select` are unchanged.
- `pack` still adds only ready units (`select.rs:536-617`). A split keeps an admission-order prefix and carries the tail forward, so in-batch dependencies stay in order.
- The final pass applies the external-import check to cached and fresh boundaries alike (`select.rs:938-944`).
- `checked_boundary` runs `refcheck`, `check_exports`, `work.fits` and the measured padded-cell `check_shape` (`select.rs:676-686`).

### B7. No guess reaches the prover unmeasured

- The calibrated proposal (`proposed`, `select.rs:98-103`) only chooses which group to replay.
- Every final group goes through `replay_boundary` (`select.rs:918-924`). It either takes the exact ordered group's checked measurement or replays the group via `checked_boundary` or the checked singleton.
- On a failed probe, `?` keeps the prior confirmed prefix's entry (`select.rs:888-899`). Unmeasured halves are replayed in the final pass.
- Each failure pushes at least one unit into a closed batch, so the loop terminates.

### C8. Records and arithmetic

All of the following match the committed records:

- the 20, 17 and 12 batch row lists and totals;
- the 130,009–171,860 and 193,581–243,798 ranges;
- the eight rejected trials at 10,279–10,829 MiB;
- the stage timings and pipeline totals (450.55 s, 798.08 s, 1,248.63 s, 37.50, 47.38 and 55.48 min);
- the 7.71 GiB K peak;
- the maximum ranks 2,585, 3,511, 350 and 232;
- zero repeats (`distinct == rule_rows` in every after-census file);
- 190,399 + 447 repeats before;
- the ten-unit table and its 3,677,771 total;
- the blocker totals 7,359,123 → 6,979,368, with the same 19 units fitting before and after;
- the scan counts (3,674 + 392 + 7 = 4,073; 59,979 − 22,315 = 37,664);
- the projection formula (14.029 × 12 → 169 batches; 7.03 h + 105.81 min = 8.79 h);
- the workspace table, which sums to 437 passed and 1 ignored. No crate or test file changed between `c41ffca` and `a4cd179`.

### C9. Decision log and section 7

- The only Appendix A change is two added rows (90 and 91). No existing row changed, and no "User" row was edited. Row 91 is labelled a drafting choice by the S3 worker, not reviewed by the user.
- The DESIGN.md hunks touch only 10.20 (new), 11.3, 11.17 and the decision log. Sections 7 and 8 are untouched.

### C10. Tests

- The eta tests fail for the intended reason.
- The planner tests cover a failed first trial, a memory-failed extension and the bisected-half cache key.

## What I could not check without building or running

- That the tests pass, the pins regenerate, and the 17- and 12-batch proofs verify. I relied on the committed records.
- That the recorder's 305 projection keys match K's bus messages field for field. I compared the reference checker's tuples for the rules I sampled. A mismatch would cost completeness only.
- How many of the 54,474 `f62ed46` successes would still fit under `6aae57c` (finding 1).
- Whether `oracle` re-inference causes the emission slowdown (finding 9).
- That kernel workers re-check padding before proving, and the 216 maximum rank for the first-35 certificate. The per-file attribution in the sample census was not decisive.
