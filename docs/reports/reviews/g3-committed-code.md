## G3 committed-code review: cut, compose and strict publication (a580ed5, base aef7c59)

**Scope.** This is a read-only review. I did not build, test or prove anything. I read the full diff aef7c59..a580ed5 (eight commits, efbfb51 to a580ed5) against:

- DESIGN §§7.6–7.8 and §8.14;
- user decisions 84, 92, 94 and 95;
- ROADMAP G3;
- `docs/reports/reviews/g3-design.md` (F1–F10).

**Trusted code read in full:**

- `vlean-verify/src/{publication,export,main,lib}.rs`.
- The trusted changes outside the requested list:
  - `vlean-circuit/src/{hash_witness,lib}.rs`;
  - the observer hooks in `vlean-refcheck/src/{lib,ranked,structural}.rs`;
  - the new `vlean-refcheck/src/dependencies.rs`.

**Untrusted code read in full:**

- `vlean-plan/src/{cut.rs, cut/glue.rs, cut/stores.rs, pieces.rs}`;
- the diffs to `pipeline.rs`, `select.rs`, `lib.rs` and `main.rs`;
- `tests/workflow.rs::judgment_split_e2e`;
- `examples/judgment_cut.rs`.

I also consulted these for context: `vlean-link/src/lib.rs` (the `proving_ctx` checks) and `vlean-import::name_string`.

### Verdict

**No soundness issue found.** Every artifact G3 adds is untrusted: the cutter, the piece certificates, the mixed segments, the prune items, the physical/logical plan split and `plan.json`. Each is decided by trusted components that already exist:

- refcheck/K per piece;
- L for before-root openings;
- J for Replace and Rearrange;
- the theorem verifier.

The new trusted code is the strict publication check and its display-name lookup. It correctly enforces the §8.14 claim: every leaf of the reconstructed after tree is a declaration interface that is recomputed from the consumer's own export, under an unconditional E → R proof. I found no input on which it accepts a judgment leaf, an opaque subtree or a relabelled entry without a hash collision.

**The design choice that matters most is the per-declaration prune.** `pieces::refine` turns one logical insertion B → A into a segment B → node(B, pieces) plus a Rearrange back to exactly A, the canonical logical root. This sidesteps the anchor problem that g3-design F4 called blocking: later logical links keep their B3 anchors, and the published manifest stays the ordinary declaration-only B3 manifest. It is sound and simpler than the staged final prune F4 proposed. DESIGN does not yet describe it (finding 6).

**The main weaknesses are in the tests:**

- The nontrivial branch of `refine` (a split declaration after a nonempty prefix, and composition with neighbours) is never exercised.
- Two of the e2e negatives do not test what they appear to test.
- AIR acceptance of cutter output is sampled very thinly.

### Findings, most important first

**1. (High, test gap.) The nonempty-base `refine` path is never exercised, even by a plan-only test.**

- `refine` is reached only through `judgment_split_e2e`. That test is `--strict --rows 12 --name idProof`, and idProof has no dependencies, so:
  - there is exactly one logical batch;
  - its before is E;
  - `retained` returns an empty list;
  - the prune has the single item the test pattern-matches (`[Item::Open { .. }]`);
  - `ends.len() == 1`, so `compose` never mixes a pruned segment with plain links.
- **Untested code paths:**
  - the left-spine items and their extra `current_on_right: false` step to the mixed root's right child;
  - the append/fill distinction;
  - layer lifting of a layer-2 prune against layer-0 links in `compose`;
  - `Plan::logical_index` across interleaved producer pieces and plain batches;
  - `pipeline::prefix` for a logical batch after a split and for interior pieces of a segment;
  - `check_planned_exports` with shifted indices.
- **No `pieces.rs` unit test exists.**
- **Not a soundness issue.** Errors would surface at the static checks in `execute` (`check_paths`, `Prune::check`, the "reconstructed job before root" ensure) or in J. But G3's "link to the actual before tree" and all of G4 depend on this path.
- **Smallest example that reaches it:** `plan tests/lean/PhaseA.ndjson RUN --coverage tests/data/phase-a.ndjson --strict --rows 12 --first 4`. Per `phase-a.ndjson`, baseP has 3 rows, baseProof 5, polyId 28 and deltaId 46. This should give one plain batch followed by two split declarations, each split appended to a nonempty B.
- **Recommendation:**
  - Factor the pre-proof validation in `execute` into a function.
  - Add a non-ignored test that plans `--first 4` (or the whole of PhaseA at 12 rows) and runs that validation.
  - Also add one ignored proof run of the same plan, so that a pruned segment is linked and joined after a nonempty prefix.

**2. (Medium, vacuous negative.) The e2e strict-publication negative fails at its first ensure.**

- `publication.check_layout(&export, mixed_policy.root).is_err()` passes the mixed root as `expected`, while `publication.after_root` is the pruned root. `check_layout` therefore returns "publication root differs from policy" at its second line and never folds a leaf.
- **What does cover the rejection:** the unit test `publication.rs::audit_every_leaf_including_batch_expansions`. It covers an unlisted judgment leaf ("strict after layout"), a judgment disguised as `useAxiom` ("interface mismatch"), a judgment in `before` ("start at E"), and a judgment `AcceptedNode`.
- **Recommendation:**
  - In the e2e, build a manifest whose `after_root` *is* the mixed root, using an explicit `after` over the segment's physical batches (judgment leaves as empty-name entries, as `refine` builds them).
  - Assert the specific error ("missing publication declaration" or "interface mismatch").
  - Also add the untested strict shapes: a `subtree` token in `after`, a `batch` token in `before`, and a duplicate subtree expansion.

**3. (Medium, negative precision.) The Link negatives run against host prechecks, and they do not target a judgment import specifically.**

- Both e2e Link negatives call `LinkProver::proving_ctx`:
  - "boundary mismatch" is the public-value comparison in `vlean-link/src/lib.rs:220`;
  - "opening does not reach" is the witness-generation `ensure` in `trace.rs:298`.
- Neither reaches an AIR constraint. This is acceptable only because L's AIR is unchanged since B1/G2, whose constraint tests remain the evidence. The report should say so.
- `paths[0][0].sibling = E` mutates the first import. `materialize` orders declaration imports before judgment imports, so this is probably a declaration import and not the judgment import the ROADMAP negative is about.
- The §8.14 cases "open it against the after root" and a stale earlier root are absent.
- **Recommendation:**
  - Select the import index by `CheckedOpening::Judgment` from the stored `Materialized::imports`.
  - Add a variant that supplies the judgment path computed against `batch.after`, and one computed against the previous piece's before.

**4. (Medium, AIR coverage of cutter output.) AIR checks touch only a handful of pieces.**

- **Where AIR (`engine.debug`) runs on cutter output:**
  - `boundary_tests`: four cuts, from PhaseA units 2, 5 and 6 and from EtaDomain;
  - the cycle test;
  - the e2e proofs for idProof;
  - the `judgment_cut` example.
- `corpus::saved_init_piece_reassembly` is the only broad sample: 24 Init certificates at three budgets. It runs with a fake `measure` (`padded_cells: 1`), so it never builds traces. It checks refcheck replay and glue only.
- **Why this matters:** f178b49 had to add `red-iota*` `rhs` roots to the K hash witness, because a cut piece replayed under refcheck but had no closed hash of the rule's right-hand side.
  - The change itself is fine. It is witness-only, all four `red-iota*` rules have an `rhs` field (`docs/rule-fields.json`), and REC_RULE right-hand sides are closed.
  - But it shows that refcheck acceptance does not predict trace generation for pieces.
  - Other rules that look up closed digests of subterms no longer hashed in the same piece would be found only at proof time.
- **Recommendation:** add an ignored corpus test that, for at least one budget, runs `KernelCosts::measure` (which builds real traces) and `engine.debug` on every piece. Report trace-generation failures separately from replay failures.

**5. (Medium, acceptance wording.) Glue runs only in tests, never on the declarations the planner actually splits.**

- The ROADMAP line is: "Glue the cutter's pieces back into a certificate and replay each glued admission."
- Today `glue` runs on:
  - PhaseA units 0, 2, 5 and 6 at fixed row budgets;
  - the 24-file corpus;
  - the boundary tests;
  - the example.
- `select` never runs it after `cut::split`, and `judgment_split_e2e` does not glue `plan.pieces`.
- The declaration that is actually proved therefore lacks the glue evidence. This includes its real `KernelCosts`-driven cut choice, which differs from the fake-cost corpus cuts.
- **Recommendation.** Either:
  - call `cut::glue` on each split's certificates in `select`, which costs one replay and fails the unit with a distinct reason; or
  - group `plan.pieces` by `logical_batch` in the e2e and glue them there.

  Either way, compare the result with the importer core (`Source::check_exports`), not only with the recording.

**6. (Medium, specification drift.) DESIGN does not record the G3 implementation.**

The range does not touch DESIGN.md. Context-free agents need DESIGN to be self-contained, so the following need text:

- **§7.8, plan.** Add:
  - the `pieces` map (physical batch → inline `Materialized` certificate, cost, logical batch and typed import/export occurrences);
  - the `prunes` map (unary join node → `Prune` items);
  - physical versus logical batch numbering. A producer piece is a batch that exports only judgments; `logical_index` subtracts producers. The manifest lists logical batches only.
  - piece certificates resume from `plan.json`, never by re-emitting. This resolves g3-design F2.
  - the row bound in `check_cert` applies to pieces;
  - `--record-rows` (default 1,048,576) is separate from the K budget. This resolves F1, except that planning runs in no memory scope.
- **§8.14 Publication.** Replace "prune smaller subtrees with composable local proofs or prune earlier in stages" with the implemented rule:
  - each split declaration is linked as a segment B → node(B, canonical(piece batches));
  - a unary Rearrange then follows, with items = the left siblings of B's right spine (plus the anchor when appending) and the declaration leaf;
  - the output root is the logical after root, so all later anchors and the B3 manifest are unchanged.

  Record also that judgment leaves are only ever imported within their own declaration's segment, which is why pruning immediately is safe.
- **§7.8 verifier.** Document `vlean-verify --strict-publication MANIFEST`:
  - it must come first;
  - it excludes `--allow-conditional` and a prior proof;
  - it requires `policy.before = []`.
  - Explain the display-name lookup, and that the axiom field of a leaf is not checked against the export (the proof certifies it).
- **§8.14 Cutting.** State the invariants the code enforces:
  - single plain admission only (`dependencies::replay`);
  - "piece references an uncompleted local slot";
  - pieces scheduled in production order;
  - the cut objective (saved rows per padded cell, over a 32-sample stride with a full fallback).

**7. (Low–Medium.) Rearrange cost is estimated, not recorded.**

- `Prune::padded_item_and_path_cells = 51·2^⌈log items⌉ + 45·2^⌈log path_rows⌉`. The constants are not derived anywhere I could find.
- The worker computes the actual padded main cells of the Rearrange context, but only prints them to stderr. They are not in the JSON job line, not in `plan.statistics` and not compared to any budget.
- No split-prune path exists. Only the 2^19 item and path capacity is checked.
- At this layout, items ≈ depth(B)+1 and path rows ≈ depth², so fit is not at risk for Init. But the ROADMAP requires "record fit".
- **Recommendation:**
  - Emit the actual cells (and items/path rows) in the `timed_worker` JSON.
  - Derive or drop the constants.
  - Add a dry `proving_ctx` fit check at plan time if a budget is meant to apply.

**8. (Low, scale.) Piece certificates are stored inline in `plan.json`.**

- Every worker process reloads and deserializes the whole plan. At G4 scale (thousands of split units, each with several pieces) this costs O(jobs × plan size) in I/O and parse time, plus plan.json memory inside the job's memory scope.
- `Materialized` does not record the source recording cap or a cut description, both of which F2 asked for.
- **Recommendation:** store each piece under `certificates/<boundary key>.bin` at plan time, and keep only the key and occurrences in the plan.

**9. (Low.) The glue oracle departs from g3-design F6 in small ways.**

None of these affects soundness. The oracle's inputs are the piece certificates only, and it never uses the cutter's renumbering or `normalize`.

- **(a) Non-injective junctions merge instead of failing.** The union-find in `identify` merges two producer rows that map to one consumer row. By decision 94 this only adds semantically valid id equalities. It can make the glued replay succeed where a strictly injective glue would fail (an Abs close that now excludes a merged copy). That is acceptable for a derivability oracle, but F6 asked for failure, so record the choice.
- **(b) Shared code with the cutter.** Glue calls the cutter's `check_import_agreement` and the same trusted observer whose graph the cutter used. If the agreement check were broken, glue's per-core slot keying would import both cores side by side. Whether refcheck then rejects them, I did not verify. The direct negative test of `check_import_agreement` mitigates this.
- **(c) Slot unification may reject a valid case.** It compares whole `Slot` rows structurally. If an imported slot's `value` presence follows `bind_value`, two pieces that bind differently would fail with "incompatible store rows". The `bind_type |= / bind_value |=` merge would then be unreachable. Unverified.
- **(d) Errors are not split by cause.** Piece replay errors inside glue propagate without a "piece invalid" versus "glue failed" distinction.

**10. (Low.) Interrupted-job coverage is thin.**

- The e2e runs `worker certificate 0` to completion before `run`, then checks `created == false`. For a piece that reuse is trivial, because the certificate is copied from `plan.json`.
- **Not tested:**
  - a kill during the K, L, J or Rearrange writes;
  - a leftover `.partial-*` file;
  - a corrupted or wrong-statement artifact that must be rebuilt (the "rebuilding … after …" path);
  - a kill between plan.json and manifest.json in `save_plan`.
- The B3 test `verify_and_resume_phase_a` may cover some of these for declaration batches. I did not check how much.

**11. (Low, trusted robustness.) The refcheck observer does not reset if `check` panics.**

- `observe_piece` sets the thread-local `ACTIVE`, runs `check`, then `take`s it. If `check` panics, `ACTIVE` stays `Some`. Every later `check` on that thread is then observed, and `s.rows[s.row]` can panic for a certificate with more rows.
- **Impact:** only the planner process ever activates the observer, and a panic is a rejection, so there is no soundness effect. When the observer is inactive, all hooks are no-ops and nothing feeds a premise check.
- **Recommendation:**
  - Use a drop guard.
  - Confirm in G5 that `check` is single-threaded. Otherwise observations from worker threads are silently lost, which costs completeness only.
- **Related planner panics:**
  - `materialize` `expect`s that every edge to a published row is ranked; a structural fact recorded during a ranked judgment row would panic.
  - `refine` indexes `a.entries[..]` and `split_measured` `unwrap`s the admission position.

**12. (Low, diagnostics.) Splitting is retried on any boundary error, which hides the original cause.**

- In `select`, `checked_boundary(..).or_else(..)` retries with a split on *any* error for a `Declaration::Simple`, not only "over budget".
- A missing rule or recorder error is then replaced by the error from the second emit, replay or split. The exclusion reason loses its original cause.
- **Recommendation:** match on the over-budget case, or chain both errors.

**13. (Note.) The strict CLI path has no test.**

- `judgment_split_e2e` calls `Verifier::verify_publication` as a library function. No test drives `vlean-verify --strict-publication`.
- The `ensure!(!allow && prior.is_none())` rule and the argument order are therefore untested.

### Trusted-code review

**`publication.rs` (`Publication::check_layout`, `Verifier::verify_publication`)**

- **Before root:**
  - `before_root` must equal E;
  - the `before` tokens must fold to E;
  - `policy.before` must be empty;
  - the proof is then checked by `verify` with `Before::Empty` and `require_unconditional`.

  So the authenticated statement is E → `policy.root`, and `after_root == policy.root` is enforced.
- **Leaves.** Every leaf that can enter the reconstructed after root goes through `Entry::leaf`:
  - batch entries;
  - explicit `entry` tokens;
  - `library_base` entries;
  - entries in subtree expansions.

  `Entry::leaf` recomputes the address and info through `check_interface` against the consumer's export, then hashes CORE with the listed axiom set (strictly increasing, canonical limbs).
- **References are restricted by position:**
  - `subtree` tokens are accepted only in `before` and `library_base`, and expansions cannot reference anything;
  - `batch` tokens are accepted only in `after`, in order, and all of them must be used;
  - unknown tokens and fields are rejected by serde (`deny_unknown_fields` on `Entry`, `Subtree` and `Publication`; an externally tagged `Token`).

  Therefore no opaque digest and no judgment leaf can enter the after tree except through a CORE preimage collision with a declaration interface, across the H(57)/H(73) separation.
- **The axiom field is not checked against the export.** This is correct: K certifies every leaf of an E-rooted root, so a declaration leaf's axiom set is an authenticated bound, and decision 84 needs only "proven declarations".
- **Subtree roles.** `role` accepts "base" and "assumptions" and confers nothing. An "assumptions" subtree inside `library_base` is harmless here, because every one of its leaves is still an interface-checked declaration under the E-rooted proof.
- **Subtree accounting.** `used == expansions` and duplicate-root rejection implement "exactly one expansion per referenced digest" (§7.8).

**`export.rs` (display names and `check_interface`)**

- **Spelling.** It joins components with "." and prints numeric components with `serde_json::Value::to_string`. This matches `vlean-import::name_string` (`Number::to_string`), so planner names resolve.
- **Ambiguous spellings** (a component containing ".", or a string component "3" next to a numeric component 3) map to several digests, and each is tried. Accepting any one of them is sound, because the check is on (address, info) and not on the name.
- **No panic on a missing prefix.** `s.name(pre)?` runs before the display lookup.
- **Error handling.** `Resolver::address` caches only on success, and `check_interface` clears `active` after each attempt, so a failed interpretation leaves no wrong cache entry and no stale cycle marker.
- **Cost.** Each leaf hashes its declaration's type (and value, for definitions) once. For Init this is about one full environment hash; record the wall time in G4.

**`main.rs`.** `--strict-publication MANIFEST` must be the first argument. It then refuses `--allow-conditional` and a fifth (prior-proof) argument. A misordered `--allow-conditional --strict-publication` is parsed as an extra positional argument and fails the argument count. No acceptance path widens.

**`lib.rs`.** It only adds `mod publication; pub use Publication`.

**Other trusted changes in the range:**

- **`hash_witness.rs`, `red-iota*` → `rhs` root.** This is a prover-side witness root. It does not change the AIRs, keys or constraints.
- **`vlean_circuit::repack_stores`** re-exports `normalize::certificate`. The cutter uses it; glue does not (as F9 asked).
- **refcheck hooks** (`dependencies::{row,index,structural,ranked,conclusion}`) are no-ops unless `observe_piece` is active, and never influence a result. Making `ranked::Fact` `pub(crate)` has no effect on behaviour.

### Decisions and ROADMAP G3 conformance

**User decisions**

| Decision | Status |
|---|---|
| 84 (strict Init from E, only proven declarations) | Met by `--strict-publication`, which runs a complete declaration-only after-tree check plus an unconditional E proof. |
| 92 (ghost entries forgotten after use) | Met by per-declaration Rearrange back to the logical root. |
| 94 (fvar(d,A) identification) | K is unchanged. Glue identifies junction operands structurally, which is consistent with the decision. |
| 95 (derivability in the unchanged catalog) | Pieces replay in the catalog. The glued certificate is an ordinary single-store derivation, compared with the unsplit core. |

**ROADMAP G3 items**

| G3 item | Status |
|---|---|
| Materialize dependency-ordered pieces, replay, cost (real traces) and schedule | Done (`cut.rs`); the real costing addresses F8. |
| Resume by real inputs | Done (pieces inline in `plan.json`; artifacts reused only after statement checks). See finding 8. |
| Link to the actual before tree | Done for a split from E. **Untested** after a nonempty prefix (finding 1). |
| Prune temporary entries | Done (per-declaration Rearrange). |
| Blocks only in batches without judgment boundaries | Done: only `Declaration::Simple` splits, and pieces are singleton batches. K enforces this too. |
| Declaration dependencies exported before the consumer | Done. Split only when every import of the recording is available, and pieces import a subset. |
| Rearrange costed with actual items, paths and cells; fit recorded; split if needed | Partial (finding 7). |
| Final declaration manifest recomputed | Done: the manifest is the logical manifest, and `execute` checks the counts. |
| Same core per shared address | Done (`check_import_agreement` in `split` and `glue`, with a negative test). Within-piece uniqueness is not asserted. |
| Open-DAG and support-set budget with per-table padding | Done (actual padded cells from traces). |
| Done criterion: several K proofs, composed from E, judgment leaves dropped, default verifier accepts | Shown by `judgment_split_e2e` for idProof as code. I did not run it. |
| Mismatched before openings | Weak (finding 3). |
| Interrupted jobs | Weak (finding 10). |
| Strict-publication negatives | Unit test good; e2e negative vacuous (finding 2). |
| Conditional-policy negatives | A judgment `AcceptedNode` is rejected. A judgment cannot be named in a policy at all. |
| All three core fields compared with the unsplit result for every split | Done in `split_measured` for every planner split. The certificate stage also compares with the importer core. |
| Glue and replay each glued admission | Tests only (finding 5). |
| Disjoint stores, different slot ids for one core, rank shift | Covered by the boundary tests (`field == "v"` asserts different slot ids) and by glue construction. |
| Polymorphic cut, definition, theorem statement, theorem whose imported Check uses an axiom, final axiom set | Covered: polyId (def, `lpb > 0`, type cut), idProof (statement), useAxiom (value cut importing the axiom; asserts the axiom set). |

**g3-design findings:**

- F1: resolved, except that planning runs in no memory scope.
- F2: resolved inline (finding 8).
- F3: resolved by a different route; the judgment placeholders are transient only.
- F4: superseded by the per-declaration prune (finding 6).
- F5: followed, since each piece is its own batch.
- F6: mostly followed (finding 9).
- F7(a–c, e): enforced. F7(d) within-piece uniqueness: not asserted.
- F8: resolved.
- F9 and F10: partially (findings 3, 10 and 11).

### Can the tests detect an incorrect cutter?

**Sources of evidence, from strongest to weakest:**

1. Per-piece refcheck replay, in `materialize` and again at the certificate stage. This catches dropped premises, dangling store rows, wrong ranks, uncompleted local slots and wrong export openings.
2. Core equality with the unsplit recording, for every planner split (`split_measured`). The certificate stage also checks against the importer core, which is independent of the recorder and the cutter.
3. Glue and replay, which depends only on the piece files. It catches pieces that replay individually but do not compose into one derivation: a missing provider, mismatched operands, inconsistent declaration cores or a misplaced rank-0 redirect. In the tests this runs on PhaseA, the boundary cases and 24 Init certificates at three budgets.
4. Trusted Link and Join at execution. Any judgment import without an earlier producer leaf, and any mutual assumption, fails here. The cycle test covers this at the `assemble` level.
5. AIR. This is thin (finding 4).

**What this means for a wrong cutter:**

- A wrong cutter cannot produce an accepted unsound result, because layers 1 and 4 together are the soundness argument.
- It can produce:
  - plan failures, which the tests would show;
  - proof-time trace failures on cases beyond the sampled ones, which they mostly would not.
- No randomized property test exists. The corpus is a fixed sample, and it uses fake costs, so the cut choices made under real costs (`KernelCosts`) are exercised only on PhaseA.

### Unverified points

- I ran nothing. Every pass/fail claim about a test comes from reading it.
- I did not check `vlean_join`'s handling of a unary Rearrange when the child is J0 and the node uses the recursive key, beyond the layer arithmetic in `join` and `compose`.
- I did not check whether `Slot.value` presence tracks `bind_value` (finding 9c).
- I did not check whether any `adm-*` row has a ranked judgment conclusion, which would make it a cut candidate.
- I did not check whether `vlean_refcheck::check` is single-threaded (finding 11).
- I did not check Init-wide strict publication completeness: quotient and primitive names under `check_interface`, and the time to interpret about 60k leaves.
- I did not check how far `verify_and_resume_phase_a` already covers interrupted-job cases for declaration batches.
