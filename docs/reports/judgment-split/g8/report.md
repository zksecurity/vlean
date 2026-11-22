# G8 machine RAM for Init with split kernel proofs

**32 GB is a reasonable single-machine configuration.** The complete surrogate recorder, including its loader, peaked at **16.53 GiB**. A machine in the 30–32 GB range can record that unit and then reuse its RAM for split proof workers. A 16 GB host can prove prepared pieces. Its 10.90 GiB allowance after the OS reserve is below both the 48690 recorder peak and the cutter’s 12.17 GiB peak RSS. A 64 GB host provides more room for concurrent workers.

| Machine RAM | Expected coverage with current recording and cutting | One-worker K budget used for whole-unit counts | Units whole | Units needing cuts | Concurrent 10 GiB proof slots by RAM |
|---|---|---:|---:|---:|---:|
| 16 GB | Record 48690 (16.53 GiB) and cut it (12.17 GiB RSS) on another host | 10 GiB | 58,451 | 96 | 1 |
| 30 GB, current machine class | All units expected, serial recording and proving | 23 GiB | 58,453 | 94 | 2 |
| 32 GB | All units expected, serial recording and proving | 25 GiB | 58,453 | 94 | 2 |
| 64 GB | All units expected, more parallel capacity | 55 GiB | 58,453 | 94 | 5 |

The counts cover **58,547 admission units and 59,979 names** in the pinned Init export. For sizing, the table treats the machine labels as decimal GB, reserves 4 GiB for the OS and other processes, and rounds a single worker’s remaining allowance down to whole GiB. Linux reports 30.60 GiB usable on the current machine, so the nominal 30 GB calculation is conservative. Each row gives two operating modes. The whole-unit counts use a single worker at the listed allowance and the 250,000-row whole-unit ceiling. The parallel column instead schedules ordinary 10 GiB workers after recording. Concurrency is a RAM estimate; all experiments ran serially. CPU throughput and simultaneous peak charges were not benchmarked.

With 10 GiB workers on **any** host, 58,451 units fit whole and 96 need cutting. The whole-unit row cap governs 94 of those 96 even on a larger host. Only 19360 and 22756 newly fit whole at 23 GiB. If sizing solely by RAM and dropping the whole-unit row cap, 58,475 / 58,529 / 58,533 / 58,546 units fit in one worker in table order. If the 150,000-row *split-piece target* is also imposed on every whole unit, 58,240 fit whole at 10 GiB. The requested census threshold for selecting the cut survey is 250,000 rows or 10 GiB.

G7 had 58,546 successfully recorded units, of which 95 exceeded the ordinary whole-unit limits. Unit 4411 is one of those 95. G8 added the previously count-only 48690, yielding **96** oversized theorems and **94** other recordings after the two targets. All 605 inductive blocks fit whole. The largest by modeled K memory is unit 16928, `Std.Iterators.Types.Flatten.IsPlausibleStep`, at 9,541 rows, 4,292,422 cells and 2,159 MiB. The largest by rows is unit 8197, `Std.Iterators.Types.FilterMap.PlausibleStep`, at 11,413 rows, 4,169,974 cells and 2,146 MiB. No other admission kind exceeds the ordinary worker limits. [Census model and machine capacities](machines.json).

### What the 45-minute survey established

89 of the 94 other theorems have a replayed plan within 150,000 rows and a modeled 10,240 MiB per piece. The overall deadline interrupted one search and left four units unattempted. Unit 38970 ran for 7.27 seconds before that deadline. Together with 4411 and 48690, 91 of 96 oversized units have measured cuts totaling 519 K pieces. Coverage of the five remaining units is extrapolated from similar theorems. Combining observed plans with the two target occupancy and duplication scenarios gives roughly 534–540 K pieces over all 96, about 1.28× their original rows and 1.91× their original padded cells. The largest planned piece requires 9,599 MiB under the K model. These are planning estimates. The largest measured survey interface had 1,325 entries (unit 36196). Its Link RAM is extrapolated beyond the 1,211-entry measured maximum. [Per-unit plans, failures and untouched units](survey.md), [cost and occupancy model](machines.json).

### Composition and recording headroom

The 21 Array Links give three observed ranges by total imports plus exports. The first band (339–340 entries, two workers) used 3.472–3.473 GiB. At 697–767 entries (two workers) the peaks were 3.825–3.833 GiB. At 938–1,211 entries (17 workers) they were 3.815–3.839 GiB. The 21 witnesses used 3,248–14,290 import-path rows. Proven child layout, the number of imports and exports, and their Merkle paths all affect Link. These observations support about 4 GiB over this range; extrapolating a slope from entry count alone would be unreliable.

For Join, the shape of the recursion mattered more than the declaration interface. Binary first-layer joins peaked at 3.696 GiB. Recursive binary joins peaked at 2.171 GiB. The final unary Rearrange, with three reconstruction items and six path rows, used 0.987 GiB. K peaked at 7.20 GiB across the entire 4411 proof. The ten completed 48690 K workers used `RAYON_NUM_THREADS=16` and peaked at 7.32 GiB before the owner stopped proving. The other 95 surrogate pieces have measured layouts and standalone replays. There is no composed surrogate declaration proof. The full recorder's 16.53 GiB charge includes the loader, file cache and kernel memory. The focused surrogate cutter peaked at 12.17 GiB RSS. The recorder, cutter and prover ran in separate phases. [Measured Link and Join interfaces](composition-memory.json), [stopped workers](48690-stopped.json), [recorder measurements](48690-record.json).

### Target measurements

The private proof of `Array.extract_append` (4411) now has a native-verified proof from the empty root. The largest process proving one of its pieces used **7.20 GiB**. The previous whole-unit census charged the unsplit layout roughly 52 GiB under the ordinary K model. Splitting exchanges memory for repeated kernel rows, boundary hashing, and recursive composition.

### What was proved for 4411

The conditional before-root holds exactly the 337 declaration entries imported by the full recording. The after-root adds the private theorem and contains no temporary judgment leaves. The native consumer verified this transition against the pinned Init export. A second proof starts at the empty root and reaches the same after-root. It uses the retained G4 publication and one new K batch for the nine missing dependency units. The strict verifier accepted with zero assumed entries. [Conditional verification](4411-conditional-verification.json.gz), [strict verification](4411-closed-verification.json.gz), [dependency workers](4411-closure.json).

The full recording replayed to the same address, information digest and axiom-set digest as the importer and the split declaration opening. Each K witness passed standalone replay. Link authenticated the imported judgments against earlier exports. The last Rearrange retained the imports and declaration and discarded the exchanged judgments. [Full recording core](4411-floor.json), [standalone replay](4411-replay.txt), [strict opening](4411-closed-opening.json.gz).

The 4411 proof pipeline used `RAYON_NUM_THREADS=8`. The K fixed-cost measurements and the 48690 K workers used `RAYON_NUM_THREADS=16`.

| 4411 measurement | Result |
|---|---:|
| Whole rows / padded cells | 1,885,335 / 485,083,524 |
| Pieces | 21 |
| Sum over pieces, rows / cells | 2,805,984 / 1,275,229,464 |
| Relative to whole, rows / cells | 1.4883× / 2.6289× |
| Largest piece, rows / cells (independent maxima) | 149,999 / 71,805,204 |
| Distinct judgments / largest judgment-only interface | 3,930 / 876 |
| Largest interface including declaration entries | 1,211 |
| Recording wall / sampled private peak | 39.34 s / 4.79 GiB |
| Cut search / full planning invocation | 148.11 s / 166.07 s |
| Conditional pipeline / native verification | 2,992.22 s / 25.18 s |
| Strict native verification | 22.91 s |
| Successful cut start through strict verification | 3,541.58 s |

The end-to-end interval includes the interruption during dependency discharge and excludes the reused G7 recording. The saved extended-root proof was validated in the resumed composition. The interrupted prune left no proof and was repeated in a new directory. [Per-piece costs](4411-plan.json), [worker measurements and digests](4411.json).

| 4411 split stage (8 threads) | Proofs | Longest / sum of worker seconds | Largest peak / sum of serial peaks (GiB) |
|---|---:|---:|---:|
| K | 21 | 54.90 / 1,100.31 | 7.20 / 136.64 |
| Link | 21 | 33.64 / 676.80 | 3.84 / 79.68 |
| Join | 23 | 48.93 / 851.47 | 3.70 / 61.17 |

Each worker ran alone with 10,240 MiB of cgroup memory and zero swap. The sum of peaks aggregates separate processes. In the additional eight-thread dependency batch, K took 34.83 s and 1.78 GiB, Link 29.31 s and 3.53 GiB, and the initial Join 33.83 s and 1.96 GiB. Four more recursive jobs lifted, extended, pruned and composed the roots. The first two have sampled active intervals and peak charges. The completed prune and compose have GNU time measurements. [Dependency discharge](4411-closure.json).

### The 48690 whole recording

At the authorized 22 GiB private cap the original recorder emitted 6,656,030 rows in 53.24 s. The coverage worker, including source replay and serialization, took 82.22 s and peaked at 16.02 GiB sampled private and 16.06 GiB of worker charge. The enclosing scope also included the loader and peaked at 16.53 GiB. The port accepted. Whole-unit replay matched the importer, and all rule bins matched the independent count-only result. The retained witness has 2,802,505 expression nodes, 237,948 expression-array nodes and 218 slots. [Recording and witness digest](48690-record.json), [G7 count-only histogram](../../init-row-census/g7/count-only-48690.json).

The layout counter uses the original host witness generator and the pinned K verifying key in a separate diagnostic build. It keeps compact input rows and visits one dense AIR at a time. It collects the same distinct abstraction-scope, axiom-union, axiom-subset and compression requests that determine the remaining heights. On 4411 all 98 active AIR indices, heights and widths agree with the ordinary full-trace census. On 48690 the 101 active AIRs contain **1,757,504,506 padded cells**, giving a modeled unsplit K reserve of **198.62 GB** (185.0 GiB). Layout counting took 54.85 s at 10,749,960 KiB peak RSS. The largest table is `expression-2` at 4,194,304 rows and width 248. [Array calibration](4411-size.json), [surrogate dimensions](48690-size.json).

The 105 surrogate pieces contain **9,083,568 rule rows and 4,507,170,540 padded cells**, giving 1.3647× the whole recording's rows and 2.5645× its padded cells. The largest piece by rows has 150,000. The largest by cells has 72,625,254. In total 3,775 distinct judgment addresses cross piece boundaries. The largest interface has 482 entries counting both directions, or 268 when counting only judgments. The cut itself took 712.94 s, within a 738.55 s planning invocation. Standalone replay accepted every piece. [Cut and public endpoint](48690-plan.json), [105 standalone replays](48690-replay.txt).

Independent verification replayed all 105 pieces and checked their dependencies. Each piece derives its exports from its imports. Every judgment import matches an earlier export on address, information and axioms. Only the last piece exports a declaration, and it matches the importer. Together these checks establish a derivation of the theorem from the 217 declaration imports under the reference checker. The plan carries no piece-to-source row map, so row-by-row coverage of the original derivation was outside that check.

All 105 K layouts were generated and measured. AIR constraint acceptance remains open for the 95 pieces without K proofs. A composed proof would also require Link to authenticate each piece’s 0–191 judgment imports and 211–217 declaration imports against its accumulated root, including rank-zero imports and multi-export prefix leaves. Join and Rearrange must discard all 3,775 temporary judgments, and the native verifier must accept the transition. Strict publication from the empty root would additionally require discharge of the declaration imports. [Independent verification, section B](../../reviews/g8-independent-verification.md#b-cut-plans).

*Lower-bound note.* Under `1700 + ceil(112 × padded_cells / 1048576)` MiB, the recorded mandatory cones establish K floors of 3,781 MiB for 4411 and 3,453 MiB for 48690. The proved 4411 plan prices at 9,370 MiB and the replayed 48690 plan at 9,458 MiB. Searches at 6 and 8 GiB for 4411 accepted 46 pieces before their chosen 62,837,896-cell subpiece exceeded the cap at 8,412 MiB. This is a search limitation. [Array cones](4411-floor.json), [surrogate cones](48690-floor.json), [trial records](4411-lower-budget-trials.json).

### Independent estimate of proving time

**The independent verifier estimates 22–35 hours for Init on one 64 GB, 16-core host, with a central estimate of 30 hours and roughly 700–800 K proofs.** The model runs one proof at a time and allows about 2–3 hours for recording and cut searches. The full Init and Mathlib totals are extrapolations. [Independent verification, section H](../../reviews/g8-independent-verification.md#h-coordinators-extrapolations).

| Work on one host | Assumed packing or cut | Estimated time |
|---|---|---:|
| 58,451 ordinary Init units | Pack 153.6 billion singleton padded cells into 63–107 billion cells across 123–261 batches | 7–16 h |
| 96 oversized Init theorems | Keep 10 GiB cuts, yielding an estimated 528–540 K pieces and about 28.2 billion padded cells | 12.6–16.5 h |
| All Init, larger-cut scenario | Re-cut those 96 for a 55 GiB K worker, assuming 60–100 pieces and 3–5 h for the oversized group | 12–23 h total |
| Mathlib with ordinary cuts | Scale the Init forecast by the observed ratio of kernel-port time | 750–1,250 proof-hours |

The verifier models a 16-thread K worker at **20 s + 0.28–0.31 s per million padded cells**, including replay, trace generation and proving. Calibration reached stacked width 8 (about 134 million cells of capacity). The measured 16-thread 48690 workers took 36.6–38.5 s for pieces of roughly 60–71 million cells. For composition, 4411’s eight-thread Join workers took 851 s across 21 K leaves, or 40.5 s per leaf. The verifier assumes 22–33 s for Link and 27–40 s for the Join share at 16 threads, giving about **70–95 s fixed per batch** including K. G8 counted 519 pieces in 91 replayed plans. The verifier’s 528–540 and G8’s occupancy-based 534–540 are projections for all 96 units. The 55 GiB re-cut scenario is unmeasured. [K phase measurements](k-fixed-cost.md), [4411 worker ledger](4411.json), [48690 worker ledger](48690-stopped.json).

The verifier ranks four assumptions by impact. First is the unmeasured packed-cell fraction of 41–70%, with the 64 GB model filling 80–100% of a roughly 511-million-cell batch. Second is the K, Link and Join overhead repeated for about 530 oversized pieces. Third is K cost beyond measured width 8, since a full modeled batch is almost four times the largest timed K. Fourth is the cost of Link and Join at 16 threads and of Link with about 3,000 imports. [Independent verification, section H3](../../reviews/g8-independent-verification.md#h-coordinators-extrapolations).

For comparison, the verifier estimates **51–57 s of native kernel time for Init** from median rates on 48 large units matched to the census. Per-call costs on small declarations could raise that estimate. The recorded Mathlib kernel-port time was 3,685.4 s versus 104.1 s for Init, about **35×**. Four Mathlib units hit the 1 GiB private-memory limit, making the ratio a lower bound on port time. Using it as a multiplier for proof-hours assumes similar proof work per port second. Mathlib’s oversized fraction and peak recorder RAM remain unknown. [Independent verification, sections H1–H3](../../reviews/g8-independent-verification.md#h-coordinators-extrapolations).

### Retained working files

G8 scratch data is under `target/g8/`. The two final 4411 proofs, their manifests, openings, policies and verification records are archived beside this report. The full 48690 witness is in `48690-recorded/`, and its 105 piece witnesses and ten completed K artifacts are in `48690-split/`, both relative to `target/g8/`. Preserve those two directories to reuse the surrogate recording and pieces directly.

After archiving any desired witnesses, the coordinator can reclaim the G8 builds, diagnostic source copy, two key-comparison builds, uncompressed 4411 certificate, trial runs, successful 4411 workers, dependency-extension directories, 48690 scan, and both survey directories. They are reproducible scratch. The original interrupted dependency prune and survey logs were retained under `4411-closure/` and `survey/`. Their completed reruns used `4411-closure-resumed/` and `survey-resumed/`. [Reproduction commands](reproduce.md).

### Closing checks

The non-proving planner suite passed 23 tests, with zero failures. Three tests that create production proofs were excluded at the owner's request. The G7 key generator was run against 5bcd48f and 25b7bd83. All eight serialized K, Link, first-layer Join and recursive Join PK/VK files compared byte-for-byte equal. The independent verifier subsequently reproduced the eight key hashes and the planner results at the reviewed state, `07ea7b7`. They checked the later diff for changes to key-generating code. The byte comparison above used `25b7bd83`. [Test ledger](closing.json), [key bytes and hashes](keys.json), [native and replay audits](audit.json), [verification dispositions](../../reviews/g8-verification-dispositions.md).
