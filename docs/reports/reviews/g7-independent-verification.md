# G7 independent verification (f543221..606e9a4)

Verifier worktree: `/root/.t3/worktrees/vlean/0b4a3eb6-c7a324f02f1bb170` at 606e9a4, own target
directory `target-verify/` (6 jobs), raw outputs under `verify/` in that worktree. Nothing was
committed. Untracked verifier-only files in the worktree: `crates/vlean-plan/examples/verify_cores.rs`,
`crates/vlean-plan/examples/delta_names.rs`, `crates/vlean-join/examples/keys_dump.rs`, a
`target/c3-native-init.ndjson` symlink to the pinned export, and `verify/` (including a
`git archive` tree of f543221 built in `verify/target-f543221`). Every run used a
`systemd-run --scope` with `MemorySwapMax=0` and at most 14.5 GB; no Link or Join proof, no full scan.

## Verdict

**Accepted with required changes.** I found no soundness defect and no equivalence or
completeness defect on Init. Every measured claim I re-ran reproduced exactly: rows, rule
histograms, export roots and certificate bytes for 225 units including all of claim 2 and the
ten largest; replay with export-equal cores; the five largest layouts; the 48690 failure point;
seven K constraint checks; an unsplit proof of 3679; all eight keys at both revisions; 368 tests;
six row pins; three G4 strict openings; the strict count and calibration checks. The required
changes are about how the 192 GB scenario and the largest declaration are stated (findings O1, O2).

## Findings by severity

### Soundness defect
None. `git diff --stat f543221 606e9a4 -- crates` touches only `vlean-trace` (recorder),
`vlean-coverage` (census driver), `vlean-plan/examples/census_cost.rs` and two Cargo.toml
dev/optional `zstd` edges. `vlean-refcheck`, `vlean-circuit`, `vlean-link`, `vlean-join`,
`vlean-cert`, `vlean-hash`, `vlean-import`, `vlean-verify`, `vlean-spike` and `third_party` are
unchanged, and none of them depends on `vlean-trace` except as a dev-dependency (checked in each
Cargo.toml). The coverage worker's acceptance check got stricter (it now also compares every
export's address, info and axiom digest with the export, `vlean-coverage/src/main.rs:284-291`).

### Equivalence or completeness defect
None found on Init.
- Coverage cross-check (`verify/` script over `certificate-reuse/init-units.ndjson.gz`,
  `init-row-census/units.ndjson.gz` and the raw `census-final/pass{1,2}/scan/units.ndjson`):
  all 54,474 first-pass `ok` units and all 58,439 first-census `ok` units are `ok` in G7. The
  list of exceptions is empty. G7 also recovers 107 of the first census's 108 unrecorded units.
- Code reading (judgment, not proof, beyond Init): `regular_args_equal` (`tc.rs:1776-1797`) is a
  pure extraction of the old inline lazy-delta code (same failure-cache insert and early return).
  The removed `try_nat_operation` in `delta_step_uncached` moved to `reduce_nat_value`, tried at
  defeq entry when both sides are closed and in the Whnf branch after core reduction, which is the
  kernel's order. The removed `Const(..) if delta` arm was unreachable. The removed whnf-mode
  projection-head unfold is subsumed by `FULL_PROJ` core reduction. New failure exits
  ("application arity differs", "different natural constructors") occur only where the kernel's
  own comparison also fails. The app-congruence refusal is now deferred until structure eta and unit
  equality have been tried, which can only accept more. `application_congruence` returns rank 0 if
  `a == b`; that is guarded by a debug assertion and unreachable after the reflexivity check.

### False or overstated claim
- **O1 (medium) — the 192 GB cost is more precise than the model supports.** Claim 9's
  "155 proofs (153–167), 11.0 proof-hours, 19.0 h" varies only the population. Using the
  script's own packing (`verify/probe_run.py`, a copy of `scripts/judgment-split-demo.py` that
  records batch members, run under `--count-strict --check`), for the central 52-batch plan I found:
  - Each batch is charged 41–70% (median 62%) of the sum of its members' *measured* singleton
    padded cells. The largest batch has 919 units, modelled at 1,698,365,416 cells against
    2,880,084,524 summed singleton cells. The 83% factor comes from 17 G6 packs of at most 10 GiB.
  - Batches are filled to exactly 183,105 MiB (192 GB) with no headroom.
  - Batches carry up to 3,149 imports (median 2,042) and up to 7,277 exports (median 708). The
    largest measured Link in DESIGN has 303 imports and one export (§10, "Measured two-child
    fit"), and the reviewer's leaf estimate stops at 2,000 imports and 256 exports
    (DESIGN.md:3166-3171). The report checks interaction and height densities
    (report.md:461-467) but not Link import and export capacity.
  - RAM per cell and K time per cell are extrapolated 13× beyond the 130 M-cell calibration.

  Change: present the 192 GB figures as an unvalidated extrapolation with a model range (my
  estimate is below), and state the Link import/export counts it assumes. Before relying on it,
  measure one pack of at least 1 B cells and one Link with about 3,000 imports and 7,000 exports.
- **O2 (low–medium) — "largest Init declaration" needs the 48690 lower bound.** The statements
  about 4411 are correctly scoped to *recorded* units. However, the owner's question was the
  largest any Init declaration needs, and the saved data say 48690 is probably larger (section G).
  `report.md:7-14` and DESIGN §10.25 should say so, with the lower bound, instead of only "size unknown".
- **O3 (note) — the projection's cut probabilities come from pre-G7 screens.** The strata
  have 3, 1, 4 and 8 screened units, and their outcomes were observed with the old recorder.
  The report acknowledges this (report.md:444-445). It probably makes 55,463 conservative.
- **O4 (note) — the 192 GB scenario uses the 10 GiB population.** The report says so
  (report.md:220). However, a 192 GB prover needs no cuts and reaches all 59,977 closed names.
  The same model, run on that population, gives 59 batches, 177 proofs, 12.5 proof-hours and 21.6 h
  end to end (`verify/probe_full.py`). At 64 GB: 180 batches, 539 proofs, 16.0 proof-hours, 25.7 h.

### Weak test
- **W1.** The six exact row pins are a Python script that needs the pinned export
  (`docs/reports/init-row-census/test-row-counts.py`). They are not in `cargo test`.
- **W2.** The six new cargo tests (`emission/kernel_order_tests.rs`) cover projection order,
  congruence and stuck-refusal preservation. They do not cover Bool reflection in either
  orientation, `reduce_nat_value` ordering, String.ofList before delta, the
  `regular_args_equal` gate, or full-spine iota with surplus arguments.
- **No weakening.** `git diff f543221 606e9a4 -- crates | grep '^-.*(assert|#\[test\]|ignore|should_panic|is_err)'`
  is empty. No file under any `tests/` directory changed. The commits named in the brief
  (675f176, 6f6a991, 01ac141, also 9a1a53d) change only emission source and dispositions text.
  They make existing tests pass and change no test. The quotient mutation test is kept passing by
  emitting the saturated-eliminator witness (6f6a991), not by editing it. The one pin edit
  (4eeb671) adds pins to a file created in this range.

### Documentation
- **D1.** No committed script generates `g7/port-steps.ndjson`, `g7/projection-check.json`,
  `g7/limit-48690.json`, `g7/air.ndjson`, `g7/proofs.json` or `g7/g4-verifications.json`
  (`git grep` of each name over `*.py *.sh *.rs`). Only the 48690 profile patch is committed. I
  reproduced their contents with my own tools; the report should commit or name the generators.
- **D2.** Row 102 and §14 q26 adopt, as coordinator decisions, kernel-order exceptions that both
  G7 reviews called "the owner's call" (`g7-pre-census.md:64`, `g7-design.md:111-112`). This is
  stated openly and does not change what is checked, but it needs owner confirmation.
- **D3.** DESIGN.md:1585 says the constructors are in §10.25. §10.25 does not name them; they are in
  DESIGN.md:1582-1584 and report.md:285-287.
- **D4.** ROADMAP dropped the open follow-up "Reduce recording time on the recovered units"
  without saying whether it was met.
- **D5.** Proof-count ranges are min–max, but hour ranges use the 2nd and 29th of 30 values. The
  report explains this; DESIGN §10.25 does not.

### Notes
- The census worker was built at b4f87b8. The later crate commits are formatting, one
  `debug_assert` and tests. My 606e9a4 release worker produced byte-identical certificates.
- The K constraint debugger (`vlean-coverage/src/air.rs:12`) builds its VK with
  `test_system_params_small(2,17,3)`. It checks constraints and commitments only and makes no
  proof. Layout ceilings and both proofs use `app_params_with_100_bits_security(24)`.

## Per-claim status

| # | Status | Evidence |
|---|---|---|
| 1 | **Reproduced** | Diff review above. I regenerated the keys from 606e9a4 and from a `git archive` of f543221 with my own serializer (K keygen at app(24), `LinkProver::new`, `vlean_join::generate_keys`, bincode). `cmp` returned 0 for all eight files. Sizes and SHA-256 equal `g7/keys.json` (K.pk 2,779,838 B `09260c40…`, J.vk 548,021 B `f793091b…`). |
| 2 | **Reproduced** | Every listed unit re-recorded with rows exactly as claimed. 22756 is 204,256 rows and byte-identical. "Before" values match the first census; 3657 and 4232 were `private-mib` at 12,297 MiB. |
| 3 | **Reproduced (sample)**, rest checked against saved data | Raw census: 58,546 `ok` and 1 `resource-limit` (48690, `private-mib` at 12,288 MiB in emit). I re-recorded 225 units: the claim-2 set, the top 10, 48690 and 200 drawn with `random.Random(20261122)`. Rows, histograms, store rows, export roots, replayed dependencies and decompressed certificate bytes all equal the census. My `verify_cores` tool replays each certificate in `vlean_refcheck` and looks up every export and import core in the export by address. All 224 were accepted with 0 mismatched cores; the export name sets equal the units' members. The 58,322 units I did not re-record are checked only through the census's own worker. 48690 native timing (572.1 ms) is saved data only. |
| 4 | **Reproduced** (largest five), arithmetic from saved data | `census_cost` on my certificates: 4411 485,083,524 cells, 42535 485,082,998, 50247 439,008,682, 4414 432,908,548, 3999 425,231,396, all equal. Stacked width ≤ 29, tallest table 2^20, 170,898,800 lifted interactions. 1,700 + 112·cells/2^20 = 53,512.5 → 53,513 MiB. The RAM table recomputed from `g7/units.ndjson.gz` with either dependency graph (syntactic, or syntactic ∪ replay) gives 30 GB: 58,539 / 59,971 / 56,421; 30 GiB: 58,540 / 59,972 / 56,429; 64 GB and above: 58,546 / 59,978 / 59,977. 48690 blocks itself and 48703 `String.fromUTF8Lossy_surrogate_append`. All 58,546 have `ceilings_ok` and no violated constraints. |
| 5 | 3679 **reproduced**; 3949 saved data only | My 3679 certificate (SHA-256 `04006c61…`, equal to the proved one) proved and verified unsplit under a 10,240 MiB scope: 30,210,046 cells, peak RSS 3,607 MiB, proof 566,832 B, 44.2 s wall while a build ran alongside (claim 32.66 s). For 3949, `proofs.json` peak 14,547,428 KiB = 14,206.5 MiB, and the formula gives 15,634.7 MiB. I did not repeat that proof (14 GB peak). |
| 6 | **Reproduced** | Constructors: `pipeline.rs:236,338,410` app(24); `vlean-link/src/lib.rs:124` leaf; `vlean-join/src/lib.rs:175` internal. From the regenerated VKs: K (4,20,2048) 100.089831 bits with 224 AIRs; L (4,17,2048) 100.011720; J0 and J (2,17,512) 100.107973. The only 5.15-bit statement is DESIGN.md:1581, now labelled as the correctness-test baseline; no other place states it as current. No G7 proof used the test preset. The historical A5 baseline table (DESIGN.md:1565-1571) and the vlean-circuit test proofs (`tests.rs:392`) did, and are labelled so. I did not audit older reports. |
| 7 | **Reproduced from saved census data**; 172 checked against the saved port list | Over the 784 units with ≥ 100,000 rows, rows / (k_infer + k_whnf + k_whnf_core + k_is_def_eq_core): median 4.385, P10 3.886, P90 4.898. All 69 units above 20 have substitution and abstraction as their largest family, at 83–99% of rows. My `delta_names` tool reads my 3679 certificate: 172 distinct red-delta constants, the same set as `port-steps.ndjson`, without Nat.sub, and 345 red-iota rows. 4055: 26 = 26. 3657: 175 = 175. |
| 8 | **Reproduced** (deterministic) | `python3 scripts/judgment-split-demo.py --count-strict --check` exits 0 (2 min): evidenced 54,315, model 54,315, projected 55,463 [54,337, 56,197], uniform 55,501 [54,362, 56,196], proved 1,683. G6 `count.json`: 4,071 / 40,842. |
| 9 | **Reproduced** as model output; see O1 | Same check: 4,531 proofs (4,342–5,307), 53.03 proof-h (51.7–60.9), 67.9 h (66.2–78.3); 192 GB: 52 batches, 155 proofs (153–167), 10.98 proof-h, 19.0 h, peak 1,698,365,416 cells. `--calibrate-g4 --check` exits 0. |
| 10 | **Reproduced** | `cargo test --locked --offline --release --no-fail-fast -p vlean-trace -p vlean-refcheck -p vlean-circuit`: 368 passed, 0 failed, 1 ignored (`judgment_piece_proof`, "production kernel proofs"). `test-row-counts.py --record` with my worker: six `ok`, exact pins. `coverage.py --air` on 1040, 1121, 1146, 3657, 3679, 4055 and 26605: seven `ok`. Five of the ten saved K sample SHA-256 values equal my re-recorded certificates (3657, 3679, 4055, 22756, 26605). I did not re-record 0, 1, 2, 210 or 2715 as certificates; 210 and 2715 passed as pins. The G4 strict openings, run with my `vlean-verify --strict-publication` on the retained proofs (`f881858e…`, `b2cfbf60…`), exited 0 with output equal to the recorded target checks, unconditional, basis empty. |
| 11 | **Reproduced** | See section H. |

## E. Count and cost in plain words

**Why the floor rose from 4,071 to 54,315, and whether the definitions match.** Both floors
count names whose unit has a current replay with export-equal cores and a *measured* K layout
within the 10,240 MiB / 250,000-row worker, and whose dependencies all qualify. In G6 only about
4,000 units had current measured layouts; 51,842 names had only a historical first-pass replay
and entered only the model. The G7 census measured a layout for every recorded unit. Of those,
58,451 fit the worker and 6 more reuse G6 fits. The concept is the same, applied to many more
measurements. The code paths differ: G6 uses `count_strict`, and G7 adds measured whole fits in
`count_census` (`scripts/judgment-split-demo.py:799-823`) on top of the G6 evidenced set.

**Why 55,463 is below the 59,977 names that fit whole at 64 GB.** The projection is for the
10 GiB / 250,000-row worker, not for 64 GB. 95 recorded units exceed that worker; 89 of them have
no reusable G6 cut. They must be split, and success is uncertain. The posterior comes from the G6
screens (large 2/3, long-failure 0/1, short-failure 1/4, other 3/8). Failed splits block their
dependants. 59,977 − 54,315 = 5,662 names wait on these units, and the median draw recovers 1,148.

**192 GB assumptions.**
- RAM per cell: 112 B/cell is fitted at ≤ 130 M cells. At that point it over-predicts
  (15,635 vs 14,206 MiB; for 3679, 4,927 vs 3,607 MiB). At 1.7 B cells it is a 13× extrapolation.
- Packing: see O1. Batches charge 41–70% of their members' summed singleton cells.
- Throughput: the K equation (34.5 s + 0.003 s/MiB) over-predicts both measured proofs by about
  1.5×. It gives about 584 s per 183 GB batch.
- Link and Join: Join cost does not depend on K size. Link verifies a K proof of fixed AIR count,
  so the K height matters little within 2^24. Link must open 2–3 k imports and hang up to 7 k
  exports per batch, far beyond any measured Link. The interaction margin falls from 12× (4411)
  to about 2× at the modelled peak (report.md:461-467). I did not run any of this; it is inference.

**Cost statement I would defend.**
- 10 GiB / 250,000-row worker, for a projected 55,500 names (54,300–56,200): 4,300–5,300 proofs,
  52–61 proof-hours, 66–78 h end to end on one machine. All pieces fall within the calibrated
  range, and the timing equations are conservative there.
- 192 GB, same population: the model gives 155 proofs, 11.0 proof-hours, 19 h. If packs cost
  their summed singleton cells (no store sharing), batches grow to about 1.7× as many. My range is
  150–270 proofs, 11–19 proof-hours, 19–28 h, until one ≥ 1 B-cell pack and one large Link are
  measured. Covering all 59,977 reachable names at 192 GB, the model gives 177 proofs,
  12.5 proof-hours and 21.6 h.

## G. Unit 48690

My run stopped where the census did. Class `resource-limit`/`private-mib` in the emit phase at
12,288 MiB sampled private memory (cgroup charge 12.98 GB) after 40.5 s. The decision-port
counters are identical: 939,580 decision calls (876,333 whnf_core), 239,726 beta, 24,931 iota,
117,571 delta.

Measurements:
- Native median: 572 ms, against 310.6 ms for 4411 (1.84×).
- Decision calls: 1.85× those of 4411.
- Port beta, instantiation and delta counts: 3.0×, 2.5× and 2.6× those of 4411.
- At 4 M live rows (saved snapshot, 6.16 GB charge), the certificate unfolds exactly the
  port's 97 constants. The projection artefact G7 fixed is therefore absent.

Inference:
- Charge is roughly linear in live rows, so the 12 GiB limit falls at about 8 M rows, with the
  certificate unfinished. Iota progress at 4 M rows was 55% of the port's.
- Applying 4411's densities to 48690's port counts predicts 3.6–5.7 M rows. That suggests the
  emission is 1.5–2× above 4411's density, but the declaration is also inherently the heaviest
  kernel workload in Init.
- At Init's 250–440 cells per row it would need about 2–3.5 B cells. The formula then gives
  220–380 GB, more than both 64 GB and 192 GB whole.
- Conclusion: mostly an inherent size, probably with some excess from per-binder substitution
  and witnesses kept inside nested transactions (depth 27–73). This is not the projection artefact.

**Next diagnostic step.** Record 48690 to completion in a larger scope, or with a count-only emission
that does not keep committed rows, to get its final rows and rule histogram. Then compare rows per
port beta, instantiate and iota with 4411, family by family, and size its trace.

## H. Documents (claim 11)

`git diff f543221 606e9a4 -- DESIGN.md` has hunks only at lines 1, 1579, 7135, 7249, 7429, 9549
and 9653. §7.3 (lines 532–565) is untouched. Appendix A only gains rows 101 and 102; no existing
row changed. Row 101 (User) reads exactly "I think number of rows should be comparable with number
of steps of the lean kernel".

Every added sentence that refers to the owner, quoted exactly:
- §14 q26: "For G7 the coordinator recommends early literal-universe congruence, the explicit
  String.ofList endpoint before delta, saturated quotient eliminators carrying surplus arguments
  through red-app, and closed Bool reflection in either orientation on a comparison re-entry." and
  "Owner confirmation of the long-term preference remains open."
- Row 102: "The change is recorder only and is adopted without a separate owner decision because it
  does not change what is checked." and "Section 14 item 26 requests the owner's long-term preference."

None of these attributes a view to the owner. The recommendation is the coordinator's, and the
owner's preference is described as still open. ROADMAP adds no owner attribution. The report's
"Question from the owner: …" (report.md:3-5) paraphrases a question; I cannot verify its wording.

## Sentences I would sign

- **Largest declaration and RAM.** The largest *recorded* Init unit is 4411, with 1,885,335 rule
  rows and 485,083,524 padded K cells. The 1,700 MiB + 112 B/cell formula, extrapolated 3.7×
  beyond the largest real proof, puts every recorded unit within 53,513 MiB (52.3 GiB, 56.1 GB).
  The one unrecorded unit, 48690, exceeded 12 GiB of recorder memory after more than 4 M rows. It
  is very likely the largest Init declaration, so the RAM needed for *every* Init declaration
  whole is unknown and probably above 192 GB with the current emission.
- **What 192 GB covers.** A 192 GB prover fits every recorded unit whole. Under dependency closure
  that is 59,977 of 59,979 names; only 48690 and its dependant are missing.
- **Evidenced and projected.** At the 10 GiB / 250,000-row worker, 54,315 names are evidenced (measured
  replay and layout with closed dependencies), and the projection is 55,463 (95%: 54,337–56,197). 1,683 are actually proved.
- **Cost.** For the projected population at 10 GiB: about 4,300–5,300 proofs, 52–61 proof-hours
  and 66–78 h end to end. At 192 GB the model gives 155 proofs, 11 proof-hours and 19 h. I would
  sign only 150–270 proofs, 11–19 proof-hours and 19–28 h, as an extrapolation that is unvalidated
  until a ≥ 1 B-cell pack and a Link with about 3,000 imports are measured. For all 59,977 names
  at 192 GB the model gives 177 proofs and about 22 h.

## Not checked

- No full Init re-recording: 58,322 units rely on saved census data.
- No 3949 calibration proof.
- No native Lean timing.
- No Link or Join proof.
- The port's unfolded-constant lists were read from saved data, not regenerated.
- Equivalence beyond Init was judged from code only.
