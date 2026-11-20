# Independent review record: B1: link implementation

Reviewer: Claude Opus 5.5, started by the coordinator as a separate read-only agent with no access to the worker's conclusions. Commit reviewed: `4a05657`. Date: 2026-11-19 to 2026-11-20. The text below is the reviewer's report, unedited. File and line references are to the reviewed commit.

---

I found no soundness gap in the B1 link, but the test evidence is weaker than it looks in a few places. I could not build a witness that the code accepts and the specification forbids. Coverage is incomplete in places, and two passages of DESIGN.md say more than the code supports. File paths are relative to the frozen checkout at 4a05657.

## Soundness (an invalid witness could be accepted)

**None found.** Per AIR against section 10.10 (`crates/vlean-link/src/air.rs`):

- **Statement, AIR 1 (180–280).** It has every specified check:
  - v boolean, v = 1 on the first row, next v = 0 on transitions.
  - b and append boolean, and each implies v.
  - Three bytes for n on v; n·inv = b on v; n = inv = 0 on v−b.
  - On v−b, Kx is the empty export constant and X = E.
  - On append, the two node lookups. On v−append, M = 0 and B = X.
  - It receives 16 PVs at proof 0 for K AIRs 2 and 3, and looks up consistency (0,0,0).
  - It sends End, Tree (on b) and Double. Every count is v, b or append.
- **AIR 42, imports (282–332).** Item, end and live are boolean. The first live row has i = 0 and A = 0. On transitions next.live = item. On item transitions i, the accumulator and the context carry over. The last row has item = 0, and the unused fields are zero on end. A single core column feeds both the fold lookup and the leaf lookup (`header(LEAF,0)`, no stratum).
- **AIRs 43 and 46, paths (334–433).** Both use `path_node` (382–391). Left and right are chosen by dir before absorption, M = P(H(83), left) is looked up, and that same M is the input of O = P(M, right). The rank check byte(r−1) is on step rows. Done rows have r = 0, the endpoint equalities, and zero unused fields. AIR 46 feeds the same dir and sibling columns to both folds.
- **AIRs 44 and 45, export trees (434–535).** AIR 44 opens the outer CORE (Kx = P(H(81), q)). AIR 45 checks nine bytes plus byte(23−e), looks up power(e, m), and has the gap and slack equations. The stock power table has only exponents 0–31 (`POW_CHECKER_HEIGHT = 32`), so with byte(23−e), m is 2^0 to 2^23, which forces m < n ≤ 2m, i.e. the canonical split.

Other checks with nothing found:

- **Columns and counts.** No unconstrained live column feeds a message except those the spec leaves free: k and d, which the provider bounds, and Dg in fill form. Every count is a boolean flag, and the inventory test asserts weight 1 (`audit.rs:378-381`). No padding row sends or receives.
- **The five checks of section 10.9.**
  1. One K proof. Stock `VerifierPvsAir` provides consistency with exact multiplicity `is_valid` and forces a valid first row, so zero or two proofs leave the bus unbalanced.
  2. The import fold uses End, the first-row zero and the transition chain.
  3. One opening per import. The Path message carries the index i, so each import gets its own opening. Its leaf is computed from the same core that is folded, and the context is chained to V.
  4. Export leaves follow K's tree in order: Tree messages carry (i, n); sizes strictly decrease; the CORE opening is checked at every singleton; zero exports are handled by the b = 0 branch. The statement's Kx is the received PV.
  5. The anchor uses one Double chain with a shared rank, sibling and direction. A detached or cyclic chain fails the maximum-rank argument because the range lookup bounds r to 1–256.
- **Formulas.** `vlean-hash` `leaf` and `node` (lib.rs:745-752), `check.py:72`, docs/hashing.md section 7 and DESIGN.md section 7.1 agree. I ran `check.py` myself: 78 cases, 136 fields, 0 mismatches. The rest of vlean-hash is unchanged (7-line diff). The K export-tree vectors are pinned to a literal historical digest, and their expected values did not change.

## Completeness or robustness

1. **Fixture providers are exact-count, unlike the stock lookup tables** (`attacks.rs:139-174`). Each honest request gets exactly one provision row with count −1. So `bad_bus(2)`, `bad_bus(3)` and `bad_bus(HASH)` fire on any change to a requested value, including a legal one. Example: `noncanonical_split` (`attacks.rs:501`) changes gap from 0 to 1, which is a legal byte; that alone unbalances bus 2 whether or not the −1 slack value is a byte. `oversized_split_exponent`, `path_length_257` and `wrapped_path_rank_…` (`attacks.rs:486-602`) have the same weakness.
   - The intended reason is established separately, by `local.rs:93-119,296-324` (the row emits a (value, 8) request) combined with the stock range-table semantics.
   - Fix: give the fixture full byte and power tables with free multiplicities and weight 0, mirroring the stock tables.
2. **Two tests are misnamed.** `missing_opening` and `extra_opening` (`attacks.rs:314-320`) change the import count against a fixed K fold, so they test an unabsorbed or extra fold occurrence (END bus), not openings. Missing and duplicate openings are covered by `each_import_has_one_path_to_before` and `reused_path`. Fix: rename the two tests.
3. **Spec negatives with no dedicated witness test:**
   - one import row whose context ≠ V, with its path consistently re-rooted. The transition at `air.rs:306-308` would reject it, but only the audit covers it;
   - a branch with XL and XR swapped while KL and KR keep their order. The "inconsistent Kx/X child intervals" test only shifts a leaf's i;
   - fill with a nonzero M;
   - a changed K cache at circuit level (checked only natively, in `standalone`).

   Fix: add one fixture mutation for each.
4. **Positive cases at production keys.** The 256-level, repeated-core and two-direction anchor witnesses are checked only with `check_constraints`/`check_logup` on the fixture. The real STARK proofs cover depth-0 fill and an append with 0 or 1 level (right side only). Fix: prove one multi-level append with both directions under the real key.
5. **What the audit actually checks** (`audit.rs:210-294`).
   - It covers all 202 scalar equations and all 62 interactions of the six AIRs.
   - On four pseudo-random windows (first/last toggled), it asserts that the DAG's sorted multiset of nonzero constraint values, and of active messages with their weights, equals a hand-written oracle.
   - A deletion counts as "detected" if removing that one entry changes the multiset on some seed. Given the equality assertion, that only means "the entry is nonzero on some seed".
   - So it is a transcription check against an oracle written in the same step, not a per-constraint attack test. It also runs on fake bus indices, so production wiring is covered only by the inventory counts.

   I compared the oracle with section 10.10 and found no disagreement.
6. **Trace generator versus AIR.** The only generator-filled values the AIR does not force are the end row's i (`trace.rs:184`, appears in no message) and padding contents. No gap is hidden by an honest witness.

## Documentation

1. DESIGN.md section 10.12 (around "Mutation testing compares…") calls the audit a mutation test against each single deletion. Fix: state that detection follows from equality with the oracle on random windows.
2. The legacy join's AIR 43 is now the new `PathAir` (`vlean-join/src/lib.rs:67`). Its statement still uses the old header-last node `P(H(83), P(l, r))` (`vlean-join/src/air.rs:263-290`), so the legacy J0/J mixes two node formulas. Section 10.12 mentions the legacy statement but not this. Fix: say explicitly that the legacy join keys are not a consistent accumulator.

## Scope

- crates/vlean-circuit, vlean-trace, vlean-refcheck, vlean-cert and vlean-import are untouched: the diff stat is empty for them.
- vlean-join changed only in tests:
  - `src/tests.rs`: the deletion audit is split, with `legacy_path_single_deletion_audit` ignored; the binary statement fixture uses the header-last node; the window slice is `[..45]`; `leaf` is called without a stratum; `sibling_import_requires_strict_descent` and `mutually_importing_batches` are ignored.
  - `tests/tree.rs`: `closed_init_tree` is ignored and moved to the new `Boundary` and `Opening` fields.
- vlean-join/src outside the tests is unchanged.
