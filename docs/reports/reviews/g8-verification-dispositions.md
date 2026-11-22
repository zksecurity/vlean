# G8 independent verification dispositions

The independent verifier accepted `07ea7b7` with documentation changes. The
six dispositions below follow the finding numbers in the archived report.
[Independent verification](g8-independent-verification.md).

| Finding | Disposition |
|---|---|
| R1 — Recorder memory | Restored the open 12 GiB private-memory target. The full 48690 recorder peaked at 16.53 GiB including the loader and the cutter at 12.17 GiB RSS. Both exceed the 10.90 GiB available on a 16 GB host after the reserve. [Open follow-ups](../../../ROADMAP.md) |
| R2 — Worker thread counts | Labeled 4411 K, Link and Join timings as eight-thread measurements, including the dependency batch. The 48690 K workers and fixed-cost K measurements used 16 threads. The verifier's 16-thread Link and Join rates are estimates, and measuring them is an open follow-up. [G8 report](../judgment-split/g8/report.md), [design §10.26](../../../DESIGN.md#1026-g8-splits-and-machine-ram-for-init) |
| R3 — Width limit | The timing headline now bounds the observation at stacked width 8. That stack has capacity for about 134 million cells, and the largest timed certificate contained 130,460,776 padded AIR cells. [K timing report](../judgment-split/g8/k-fixed-cost.md) |
| R4 — 16 GB host | Both machine tables now specify that 48690 requires external recording and cutting. An ordinary worker fits locally once it receives a prepared piece. [Machine estimate](../judgment-split/g8/report.md), [design §10.26](../../../DESIGN.md#1026-g8-splits-and-machine-ram-for-init) |
| R5 — Key-check revisions | Preserved the revisions used in the byte comparison, `5bcd48f` and `25b7bd83`. The verifier reproduced all eight pinned hashes from the retained files and inspected the later diff through `07ea7b7` for changes to key-generating code. [Key evidence](../judgment-split/g8/keys.json), [verification §F](g8-independent-verification.md#f-nothing-checked-changed) |
| R6 — Cutter and replay | The verifier found no soundness issue. The report and design state the logical result of the 105 replays, the dependency order and the remaining production checks for 48690. The roadmap tracks the composed declaration proof. [Replay evidence and its limits](../judgment-split/g8/report.md#the-48690-whole-recording), [verification §B](g8-independent-verification.md#b-cut-plans) |

The G8 report and design also record the verifier's serial 64 GB proving-time
estimate, calibration range and dominant assumptions. The roadmap tracks the
five outstanding ordinary-worker plans, packed K measurement, larger-budget
cuts and 16-thread composition timings.
[Time model](../judgment-split/g8/report.md#independent-estimate-of-proving-time).
