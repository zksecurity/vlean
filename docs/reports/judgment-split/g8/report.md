# G8 split proofs for the largest Init admissions

The private proof of `Array.extract_append` (4411) now has a native-verified proof from the empty root. The largest process proving one of its pieces used **7.20 GiB**. The previous whole-unit census charged the unsplit layout roughly 52 GiB under the ordinary K model. Splitting exchanges memory for repeated kernel rows, boundary hashing, and recursive composition.

### What was proved for 4411

The conditional before-root holds exactly the 337 declaration entries imported by the full recording. The after-root adds the private theorem and contains no temporary judgment leaves. The native consumer verified this transition against the pinned Init export. A second proof starts at the empty root and reaches the same after-root. It uses the retained G4 publication and one new K batch for the nine missing dependency units. The strict verifier accepted with zero assumed entries. [Conditional verification](4411-conditional-verification.json.gz), [strict verification](4411-closed-verification.json.gz), [dependency workers](4411-closure.json).

The full recording replayed to the same address, information digest and axiom-set digest as the importer and the split declaration opening. Each K witness passed standalone replay. Link authenticated the imported judgments against earlier exports. The last Rearrange retained the imports and declaration and discarded the exchanged judgments. [Full recording core](4411-floor.json), [standalone replay](4411-replay.txt), [strict opening](4411-closed-opening.json.gz).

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

| 4411 split stage | Proofs | Longest / sum of worker seconds | Largest peak / sum of serial peaks (GiB) |
|---|---:|---:|---:|
| K | 21 | 54.90 / 1,100.31 | 7.20 / 136.64 |
| Link | 21 | 33.64 / 676.80 | 3.84 / 79.68 |
| Join | 23 | 48.93 / 851.47 | 3.70 / 61.17 |

Each worker ran alone with 10,240 MiB of cgroup memory and zero swap. The sum of peaks aggregates separate processes. In the additional dependency batch, K took 34.83 s and 1.78 GiB, Link 29.31 s and 3.53 GiB, and the initial Join 33.83 s and 1.96 GiB. Four more recursive jobs lifted, extended, pruned and composed the roots. The first two have sampled active intervals and peak charges. The completed prune and compose have GNU time measurements. [Dependency discharge](4411-closure.json).

### How much memory a cut requires

The planner reserves `1700 + ceil(112 × padded_cells / 1048576)` MiB per K proof. The proved 4411 cut fits **9,370 MiB** in this model. Any cut of the same recorded provider graph with the cutter's store retention needs at least **3,781 MiB** in the model. Row 1,884,855 (`check-lam`) brings 26,098 rule rows and 54,561 expression rows into its piece even when every cuttable prerequisite is imported. Two searches with an initial target of 70,000 rows accepted 46 pieces before encountering a 62,837,896-cell piece priced at 8,412 MiB. Both trials failed their respective caps of 6,144 and 8,192 MiB. These searches do not establish a global minimum. The **7.20 GiB measured peak** is the direct worker observation on the proved cut. [Mandatory cones](4411-floor.json), [budget trials](4411-lower-budget-trials.json).

### The 48690 whole recording

At the authorized 22 GiB private cap the original recorder emitted 6,656,030 rows in 53.24 s. The complete worker, including source replay and serialization, took 82.22 s and peaked at 16.02 GiB sampled private or 16.06 GiB charged to its scope. The port accepted. Whole-unit replay matched the importer, and all rule bins matched the independent count-only result. The retained witness has 2,802,505 expression nodes, 237,948 expression-array nodes and 218 slots. [Recording and witness digest](48690-record.json), [G7 count-only histogram](../../init-row-census/g7/count-only-48690.json).
