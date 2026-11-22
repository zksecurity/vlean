# Production K timing through stacked width 8 (about 134 million cells of capacity)

| Unit | Padded AIR cells | Stacked columns | Commit | LogUp/GKR | Constraint sumcheck | Stacking reduction | WHIR opening | Other prover | Prover total | Process wall |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 306,852 | 1 | 8.42 | 0.79 | 0.07 | 0.09 | 10.26 | 0.02 | 19.66 | 19.98 |
| 3679 | 30,210,046 | 2 | 8.70 | 4.29 | 0.84 | 0.31 | 10.58 | 0.05 | 24.77 | 28.15 |
| 3949 | 130,460,776 | 8 | 8.91 | 15.64 | 2.57 | 1.08 | 10.10 | 0.09 | 38.39 | 56.40 |

Means of two verified, unsplit proofs per certificate, in wall-clock seconds on 16 CPU threads. Phase columns partition the prover total before rounding.

**A tiny K took about 20 seconds on 16 threads. Commitment and opening costs were nearly constant over the measured widths 1, 2 and 8.** Width 8 holds 2²⁷ cells (about 134 million). The largest timed input had 130,460,776 padded AIR cells. Across those three widths, 17–18 seconds went to hashing the main commitment and finishing WHIR after column batching. Wider commitments can require additional hash permutations per row. The 27-second intercept inferred from two historical proofs overstates the measured tiny-proof cost. With the same two certificate hashes, G7 measured 29.33 and 37.63 seconds and this run averaged 24.77 and 38.39. The historical logs contain no phase timings to explain that difference. [G7 measurements](../../init-row-census/g7/proofs.json).

## Each run, from process start through exit

| Unit / run | Spawn to main (ms) | Generate key (s) | Read (s) | Replay (s) | Generate traces (s) | Prove (s) | Verify (s) | Wall (s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 / 1 | 2.2 | 0.221 | <0.001 | 0.001 | 0.023 | 19.804 | 0.067 | 20.137 |
| 0 / 2 | 1.7 | 0.198 | <0.001 | 0.001 | 0.025 | 19.507 | 0.063 | 19.816 |
| 3679 / 1 | 1.5 | 0.190 | 0.067 | 0.176 | 2.873 | 25.259 | 0.071 | 28.708 |
| 3679 / 2 | 1.7 | 0.199 | 0.065 | 0.165 | 2.744 | 24.280 | 0.069 | 27.598 |
| 3949 / 1 | 2.1 | 0.196 | 0.459 | 1.327 | 15.420 | 38.631 | 0.073 | 56.327 |
| 3949 / 2 | 2.4 | 0.198 | 0.508 | 1.490 | 15.803 | 38.149 | 0.072 | 56.472 |

Each fresh process generated the production K key, replayed the certificate, generated its traces, proved, verified and compared both public commitments with replay. Wall time includes trace release, proof serialization, instrumentation and process exit. The inputs were read into the filesystem cache for identity checking before each launch. Runs were serial on the 16-core AMD EPYC-Rome host with `RAYON_NUM_THREADS=16`. CPU idle in the second before each launch ranged from 95.3% to 99.9%. The processes peaked at 1.68, 3.52 and 13.86 GiB RSS inside 10, 10 and 20 GiB swap-free scopes.

## Where the seconds go

| Mean seconds inside the phase | 0 | 3679 | 3949 |
|---|---:|---:|---:|
| Commitment coefficient conversion, transpose and DFT | 0.70 | 0.79 | 1.13 |
| Commitment row hashing | 3.82 | 3.90 | 3.77 |
| Commitment Merkle digest layers | 3.89 | 3.91 | 3.76 |
| WHIR column conversion and batching | 0.38 | 0.41 | 0.67 |
| WHIR after column batching | 9.88 | 10.17 | 9.43 |
| Of that last row, encoding and Merkle commitments for folded codewords | 8.04 | 8.24 | 7.84 |

- **Commitment.** The AIRs contributed their individual power-of-two padded heights. Their data occupied one, two and eight columns of height 2²⁴. Reed–Solomon encoding doubles that height to 2²⁵. Each proof therefore hashes 33,554,432 codeword rows and builds a digest tree with that many leaves. The leaf sponge absorbs eight field elements per permutation, so all three widths cost one permutation per row. Encoding and data movement grow with width. Widths above eight can also increase leaf hashing. [CPU commitment implementation](https://github.com/openvm-org/stark-backend/blob/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/cpu-backend/src/merkle.rs#L285).
- **Constraints.** The inputs had 73, 98 and 104 present AIRs, with 156,512, 9,915,280 and 45,408,496 lifted interactions. LogUp sizes its input from the sum of interaction columns times each AIR's height, lifted to at least 16 rows. GKR checks that input. Batch sumcheck evaluates the active AIR constraints over their own domains, with the tallest AIR setting the round count. In the table, LogUp/GKR runs from the start of the CPU constraint routine through the end of fractional sumcheck. The remaining interval includes round zero and the multilinear constraint rounds. Their combined time grew from 0.86 to 18.21 seconds. [CPU LogUp and batch sumcheck](https://github.com/openvm-org/stark-backend/blob/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/cpu-backend/src/logup_zerocheck/mod.rs#L1348).
- **Opening.** The stacking reduction grew from 0.09 to 1.08 seconds. WHIR converts the committed columns, batches them into one evaluation vector of length 2²⁴, then folds and commits progressively smaller codewords. That initial domain and the round schedule apply even at width one. Column conversion and batching depend on width, as do the initial queried row payloads. Most of the observed opening cost came from the folded-codeword DFTs and Merkle commitments, which share the same schedule at all three widths. [WHIR implementation](https://github.com/openvm-org/stark-backend/blob/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/cpu-backend/src/whir.rs#L45).
- **Kernel tables.** The fixed range table contributed 65,536 rows of width two in every proof. The Poseidon2 AIR had 128, 16,384 and 16,384 rows of width 301, driven by the distinct compression inputs. Even all AIR constraint and lookup work together took only 0.86 s on the tiny input. The dominant near-fixed time was spent hashing the proof system's commitment trees and opening its batched polynomial. [Kernel witness construction](../../../../crates/vlean-circuit/src/witness.rs#L1266).

## Existing Link and Join comparison

The 4411 workers used `RAYON_NUM_THREADS=8`. The log records **33.224 s** for Link 0 (334 imports, 762 exports) and **48.823 s** for Join 21 (first layer, two children). Those are whole-worker intervals. The retained logs contain no startup, replay, trace or prover phase breakdown for either job. [4411 worker records](composition-memory.json).

## Reproduction

From the repository root run `bash docs/reports/judgment-split/g8/timing/run.sh target/g8/new-fixed-cost` on an idle host. The example uses the G8 closing sources in a diagnostic checkout and subscribes to existing backend spans. The production proof path, parameters and keys are the same as in `census_prove`. The archive contains the six raw span timelines, per-AIR dimensions, certificate hashes, phase derivations and verifier results. Run `timing/summarize.py` with the run directory and an output archive path to regenerate it. [Measurements](k-fixed-cost.ndjson.gz), [measurement example](timing/k_timing.rs), [phase calculation](timing/summarize.py).
