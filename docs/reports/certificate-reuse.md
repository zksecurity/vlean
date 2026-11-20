# Certificate-wide reuse of derived conclusions (S3)

## Baseline and independent review

At 5ebea3f the recorder reconstructs an ordinary admission in one hook, after the official port checks the declaration. Each hook installs an empty operation cache keyed by ordered universe scope and the query. Direct and family inductive reconstruction can call the recorder outside such a hook. Structural operations already share a transaction journal across admissions. A committed inner operation retains its undo records for its parent. A rollback drops later providers and restores the rule buffers, arrays, scope, local mappings and admission ranks.

The 20 S2 kernel certificates for the 3,450-unit strict selection contain 4,084,892 rows. Instantiating the catalogue conclusion with wire identifiers counts 190,399 earlier repetitions (4.66%). The largest contributions are check-const (29,560), check-app (23,965), red-app (23,231), red-beta (15,829), red-trans (12,323) and red-delta (9,174). In the first-35 certificate, 447 of 6,229 rows repeat. Its largest contributors are locals-after-nil (101), check-sort (64) and check-const (50). These counts describe displayed conclusions. Admission, publication and computed helper rows can have additional bus fields. The underlying census groups each certificate independently and attributes a repeat to the later rule even if the earlier provider used a different rule. [Per-rule baseline records](certificate-reuse/baseline-by-rule.ndjson.gz).

In six typical units, wire identifiers yield 471 repeats out of 55,785 rows. Interning level and expression structure while keeping each free-variable identifier distinct gives 670. Additionally interning free variables by level and carried type gives 2,595, reproducing the independent structural census. Of the 2,124 extra matches, 1,925 depend on treating equal local descriptors as interchangeable. Abs matches the variable by identifier. With a different identifier, a consumer can lose its premise or fail its bound check. At binder opening, a variable whose level is at least the fv-bound of every subject is fresh for those subjects. [Identity experiment](certificate-reuse/baseline-identities.ndjson).

A source or target universe order changes the meaning of a raw level parameter. The materializer keys a level by its handle and full scope if it has parameters. For expressions it retains scope for both parameter-bearing terms and terms containing a free variable, whose carried type can mention parameters. Closed terms share across scopes. Array cells are interned by translated children. Distinct ambient locals can have identical descriptors. Arena handles remain valid across admissions only while the arena is retained. The batch checks its retention stamp and the frozen interfaces of referenced slots. Nested validation explicitly accounts for rollback of its own scratch suffix.

Check and Infer are different facts. DefEq is oriented. A reduction operation can choose different outputs according to delta permission, and one delta step is a separate operation. A reduction that proves a prefix but stops with a specific refusal cannot be cached as a completed operation. A reflexive result can omit the premise entirely. These distinctions apply to operation shortcuts even when two completed derivations deliver the same Red fact.

Ordinary consumers compute one plus the maximum of their actual premise ranks and floor. An earlier row in emission order can have a higher rank than a newly attempted derivation. Returning its actual rank allows that maximum to order the consumer correctly. Direct admission includes prior constructor-field ranks. Family formation computes the first rank from its premises and the previous admission. The member and constructor floors include their collected premises. The seal and its publications share the last rank. Nested publication also balances same-rank chain links. Imports supply rank zero. K range-checks ranks and strict differences in 28 bits. The highest rank in the 20 historical packed certificates was 2,340.

Claude Opus 5.5 performed the first read-only independent review. It identified three requirements for interning. Source scope must be supplied before a row can hit, since patching the most recently appended row after a hit would modify a different row. A fact must use the same per-field scope as the materializer. The key must include actual bus arguments, including computed fields such as the block root derived from member specifications. The review also identified fixed-rank publications, rollback after child commit, hits at the live-row cap and mutable environments as cases for explicit checks. It confirmed the difference between the wire and structural counts. The review proposed starting with common leaves. The owner's scope includes repeated structural and helper facts as well.

## Wire identity and the raised-cap measurements

The ten largest successful units have 29,849 earlier repetitions in 3,969,116 rows by exact wire identifiers. The independent structural census reports 291,345. Both methods find 15,013 earlier `red-proj` conclusions in 24,061 such rows (62.4%). The aggregate hides a range from 24.6% to 72.1% across these units. All ten per-rule distributions, the six typical units and all 20 actual S2 packed certificates are in the compressed baseline. [Companion measurements](raised-cap-retry.md).

| Init unit index | Baseline rows | Distinct wire conclusions | Earlier wire conclusion | Structural repeats |
|---:|---:|---:|---:|---:|
| 3566 | 831,820 | 824,156 | 7,664 | 8,736 |
| 18394 | 796,723 | 793,732 | 2,991 | 257,846 |
| 44212 | 298,006 | 295,652 | 2,354 | 2,757 |
| 41518 | 294,789 | 292,482 | 2,307 | 2,764 |
| 50762 | 293,109 | 290,615 | 2,494 | 2,723 |
| 17656 | 292,614 | 290,199 | 2,415 | 4,138 |
| 57763 | 291,493 | 289,085 | 2,408 | 2,677 |
| 30894 | 291,468 | 289,059 | 2,409 | 2,675 |
| 5172 | 290,528 | 288,054 | 2,474 | 2,728 |
| 13577 | 288,566 | 286,233 | 2,333 | 4,301 |

The simulated packs in the companion report start from separate certificates and compare structural hashes. The S2 measurements above start from the planner's packed certificates, where existing structural operations already share the raw-handle cache. Scopes and fresh binder witnesses still fragment the old stores. With positional sharing and validated binder witnesses, the real matched 3,450-unit plan shrank from 4,084,892 rows in 20 batches to 2,613,970 in 17 (36.0%). The same 3,911 addresses are exported. The strict first-35 selection fell from 6,229 to 5,116 (17.9%) in one batch. Wall times with eight Rayon threads were 17.47 s for its plan, 15.87 s for its certificate worker and 247.53 s for the 3,450-unit plan. S2's 3,450-unit plan took 282.86 s. The planner used the old matched indices as an eligibility filter and replayed every selected singleton and every candidate batch with the new recorder. [Counts for every batch](certificate-reuse/matched-plans.json).

Six trace tests cover the provider policy for all catalogue rules, wire-level uniqueness and reference replay on individual units and mixed batches, positional sharing between two admissions with a must-reject rank mutation, independent source and target scope orders, rollback at a full row cap, and an invalid declaration between two valid admissions. All four cache and pre-hash pin pairs match the committed S2 record. [Pin pairs](certificate-reuse/key-pins.json).
