## G3 design review: cut and compose (checkout /root/vlean at 8e73376)

**Scope.** I read DESIGN §7 (7.1–7.8), §8.14 with 8.14.1–8.14.5, §10.19–10.21 and ROADMAP G3. I also read the code that G3 extends:

- the planner: `vlean-plan/src/{lib,select,pipeline,tree,publication}.rs`;
- the reference-checker piece helpers: `vlean-refcheck/tests/replay/judgment_boundary.rs` (`split`, `glue`, `disjoint_delta_…`) and the new `vlean-refcheck/src/dependencies.rs`;
- the recursive boundary: `vlean-link/src/lib.rs`, `vlean-join/src/trace.rs` (Rearrange limits) and `vlean-verify/src/{lib,publication}.rs`.

HEAD moved from aef7c59 to 8e73376 while I was reading (efbfb51 added the strict layout check; 8e73376 added the replay observer). The working tree also holds uncommitted G3 work: `vlean-plan/src/cut/stores.rs`, and `repack_stores` in `vlean-circuit/src/lib.rs`. I mention it only where it bears on the design. I made no builds and edited nothing else.

### Verdict

I found no soundness counterexample. Everything G3 adds is untrusted: the cutter, the piece certificates, the mixed plan layout, the prune shapes and the manifests. Each is checked by trusted components already in place:

- replay and K per piece;
- L for before-root openings;
- J for Replace and Rearrange;
- the theorem verifier, and the strict layout check of efbfb51, for publication.

That check rejects judgment leaves even when they are disguised as declaration entries (see F3).

The findings are specification and pipeline conflicts that would block the G3 acceptance commands or weaken what the tests prove:

- **F1–F3** each break a named G3 acceptance condition in the current pipeline: the forced split, resume, and the final manifest.
- **F4** shows that one of the two §8.14 pruning fallbacks cannot be built on the B3 layout, and specifies a staged prune that can.
- **F6** is about the independence of the equivalence oracle.

### Findings, most important first

**F1. The recording cap is tied to the K budget, so the forced-split test cannot record the declaration it has to cut.**
- `Budget::recording_limit` (select.rs) caps the recorder at `min(budget.rows, memory fit, 2^24)`.
- The pipeline's `certificate` worker calls `Source::emit(indices, p.budget.recording_limit())` inside a `MemoryMax=budget.memory_mib` scope.
- `judgment_split_e2e` lowers the budget to force several K proofs. That lowers the recorder cap below the size of the unsplit derivation, so `emit` fails with "over budget" before any cut is possible.
- §8.14 Cutting starts from "a recorded derivation or report its recorder limit". That only makes sense if the recording budget is separate from the piece budget.
- **Required:**
  - a separate recording budget (rows and MiB), stored in the plan;
  - a certificate-job scope sized to that budget, not to the K budget;
  - `check_cert`'s row bound applied to pieces, never to the source recording.
- **Feasibility.** At the default 10,240 MiB, the memory fit admits about 79.95M cells, or about 493k rows, under the 160R projection. §10.19 measured 1.73 GiB to emit 504k rows. The 4,073 S3 resource-limit units hit the recorder cap, not the K budget. Cutting cannot recover them unless recording is given more room than K. G4's count should keep "recorder-limited at cap X" separate from "too large for K".

**F2. Piece certificates cannot be re-emitted, so resume must use persisted inputs.**
- The `certificate` stage today regenerates a batch from unit indices. A piece is not a function of its unit indices: it is a function of the source recording, its recording cap, the cutter and the selected cut.
- Every judgment core, and so every planned root, depends on that output. §7.5 says "the planner computes every root before any proving" from export data without type checking. That is no longer true for mixed roots: they exist only after cutting and replaying.
- **Required:**
  - The planner persists every replayed piece at plan time under the existing boundary key, `certificates/<compress(import_chain, export_root)>.bin`.
  - Each piece batch records its source unit index, recording cap, cut description and boundary commitments.
  - The worker for a piece batch only loads and validates the persisted file.
  - If the file is missing, the worker either re-records and re-cuts deterministically, accepting the result only if the boundary key matches, or fails with a replan instruction.
- This keeps "resume jobs by their real inputs" sound in the existing sense. A reused K proof has the identical statement, because the key binds both commitments.
- DESIGN §§7.5 and 7.8 need a sentence on this. As written, they still describe declaration-only planning.

**F3. The plan's manifest serves as both intermediate layout and publication; pruning splits these roles.**
- **Current coupling:**
  - `pipeline::prefix` rebuilds every join's before root from `manifest.batches[..count]` under the canonical library shape.
  - `execute` requires the final node's after root to equal `manifest.after_root`.
  - `tree::Entry` has no judgment variant.
  - `Arena::entries` (the import-path lookup in `assemble`) is filled only by `Arena::leaf` on declaration entries.
- **After a Rearrange**, the published after root is the pruned root, while every link and join before root is an unpruned mixed root.
- **Required:**
  - Keep an intermediate plan layout holding the tagged occurrences of §8.14 Publication. A judgment occurrence records kind, operand digests, kl, kr, the triple, and a (piece, boundary index) reference. `Arena::entries` must index those leaves too.
  - Add a Rearrange node kind to `ProofNode`, with its items.
  - Publish a declaration-only manifest using the explicit `after` form.
- **Constraints from the strict check:** `check_layout` requires every listed batch to be used, in order, and every `Entry` to pass `check_interface`. Mixed batches must therefore be dropped from the published `batches` list and renumbered. Their declaration leaves become `entry` tokens.
- **Disguised encoding.** A judgment core can be written as an `Entry` with a dummy name, because its address and info are ordinary digests and its axiom list is empty. The efbfb51 test shows strict publication refuses this ("interface mismatch"). The theorem verifier only opens the named theorem. So this is not a soundness hole, but the planner must not use that encoding internally, because it would make strict failures look like data errors.

**F4. "Prune earlier" and "composable local proofs" do not fit the B3 layout; a staged final prune does.**
- **Why the two fallbacks fail:**
  - `assemble` derives each anchor from the batch count, under the canonical right-child descent, and fixes every link root in advance. A Rearrange in the middle of the chain changes the shape, so the anchors of later links are invalid unless the planner recomputes them with a non-canonical anchor rule.
  - Each join over a batch range proves R_{i−1} → R_j on whole-library roots. No proof has a mixed subtree as its after root, so there is nothing local to Rearrange.
- **Recommended: prune only after the last link, in sequential stages.**
  - Stage s rearranges the proof C → Q_{s−1}.
  - Its items are the fine items of one region: retained declaration leaves, or maximal judgment-free subtrees.
  - It also keeps the region's complement whole: at most one sibling per level on the region's root path.
  - Choose the output shape so that the next region sits near the root.
  - The cost is about the region's fine items times their depth, plus depth² per stage. Any region down to a single batch's export tree X_j can be handled. Rearrange items must be subtrees of the input root, and this respects that.
- **Fit test.** Run `vlean_join`'s `proving_ctx` as a dry run. It enforces items ≤ 2^19, path rows ≤ 2^19, the stacking width and the LogUp count, and estimating these is less reliable than running it. Record the item count, path lengths and padded cells per stage, as G3 asks.
- **Export order.** Put each producer's judgments in a judgment-only batch and the admitting piece's declaration in a declaration-only batch. Each judgment batch is then dropped whole and each declaration batch is kept whole, which minimises items. Mixed batches stay legal, but they cost up to popcount(n) items each.
- §8.14 Publication should replace "prune smaller subtrees with composable local proofs or prune earlier in stages" with this staged final prune. A mid-chain prune is possible only if it is planned before any link, with recomputed anchors.

**F5. How a batch certificate is built from pieces plus other units is unspecified.**
- One K proof needs one certificate. Today it comes from one recording of the batch's units.
- A piece cannot be re-recorded together with other units. Co-packing, which the G3 rule "Place blocks in batches without judgment boundaries" implies, needs a certificate merge:
  - a disjoint union of stores, with per-tag `seq` renumbering;
  - mixed boundaries concatenated in the planned order;
  - ranks kept per part.
- Duplicate imported slots for the same core are acceptable: K counts one import occurrence per imported slot row, and both occurrences open to the same leaf.
- **Recommendation:** for G3, prove each piece as its own batch. Alternatively, re-cut the adjacent pieces of one declaration as a single piece. Specify the merge, with its own replay, in G4 when repacking.
- `Source::check_exports` and `check_planned_exports` must allow judgment exports next to whole public units. A merged batch must also satisfy the block exclusion, which K enforces through `BatchMode`.

**F6. The equivalence oracle must be built from the pieces, not from the cutter's renumbering.**
- **Why the existing helpers are not independent:**
  - `judgment_boundary.rs::split/glue` clones the source certificate into both pieces, so glue is a union of rows with identical ids.
  - The uncommitted `cut/stores.rs::restrict` keeps the original ids until `repack_stores` runs.
  - A glue that inverts that repack mapping only re-checks the cutter's own bookkeeping.
- **Specified oracle.** Its inputs are the piece certificate files and the plan's occurrence records only.
  1. Unify declaration slots by the full core: address, info and axioms, plus identical `info_fields` and `recursor_rules`. OR together `bind_type` and `bind_value`.
  2. At each junction, map the producer's export operands onto the consumer's import operands by a parallel structural walk. Fail on a non-injective map. Copy all other producer rows disjointly.
  3. Shift ranks per piece in schedule order.
  4. Point each consumer premise that read the rank-0 imported judgment at the shifted provider rank. The tuple, or the observer run on the consumer piece, identifies those premises.
- **Avoid global hash-consing.**
  - rules.md says plain DefEq and congruence steps use only positive id matches. Optional premises (`optional_red`, `optional_eq`) and structural keep/miss rows are still guarded by id equality.
  - Merging ids globally is probably harmless for plain admissions, but it can cause spurious failures.
  - Report "glue failed" separately from "piece invalid".
- **Comparisons.**
  - Compare the three core fields against both the unsplit replay and the importer core, `Source.cores` from `vlean-import`. The importer core is independent of the recorder and of the cutter.
  - Because the admitting piece keeps the whole type and value, equal cores are close to automatic. The glued replay is the real evidence of equivalence.
  - Optionally recompute a sample of judgment cores with the Python vector hasher (`crates/vlean-hash/vectors/check.py`).
- The fixtures named in G3 still apply: disjoint stores, different slot ids for one imported core, and a rank shift.

**F7. Ordering obligations to state as planner invariants.**
- (a) **Cut only singleton plain admissions**, as `dependencies::replay` already requires. Then no judgment operand mentions a locally admitted slot. Every reached slot is a rank-0 declaration import in both the producer and the consumer. A piece's dependencies are its declaration imports plus its judgment imports, and the S2 readiness in `pack` already handles those once pieces are units with these `deps`/`cores`.
- (b) **Assume mode must never assume a judgment core.**
  - Today a missing producer surfaces as "missing earlier import". The verifier also refuses: `AcceptedNode` cannot name a judgment, and the strict layout rejects one.
  - State the rule: a failed producer is a failure of the declaration it serves, which is then excluded (strict) or assumed as a declaration (assume mode).
- (c) **The strict closure removes whole declarations.**
  - If any piece fails, the declaration and its dependents are dropped.
  - If a declaration is dropped, its unused pieces are dropped and not proved.
- (d) **Same core per address.** Within one recording, imports come from `Boundary::from_export`, so "same core for every shared address" holds trivially. Keep the assertion anyway; it becomes meaningful for merged batches (F5) and across replans. Also assert one imported slot per address within each piece.
- (e) **Proof-only constants.** A theorem's dependencies include constants used only in its proof. Their declarations must be under the before root of every piece that reaches them.

**F8. The planner's budget does not see what pieces cost.**
- **What is missing.**
  - `Work::mib` projects 1,000,000 + 160R + 256X cells.
  - `check_shape` builds real traces only when that projection uses at least half the memory above the fixed reserve.
  - Pieces are small, so the check is skipped. Neither the open-hash rows, the support sets, the openings nor the closed leaf digests are counted.
  - §10.21 measured 354,240 padded set cells for a single 32-domain Check.
  - `check_cert` counts rule rows only.
- **Required.** Compute actual padded cells from traces for every candidate piece. The traces are small, about 140k cells, and the keygen is shared.
- **Cut objective.**
  - Each piece pays about 33 s for K, 28–33 s for L and 17–30 s for J, at about 1.8 GB.
  - So minimise the number of pieces by cutting close to the budget, and prefer closed or low-support operands.
  - An imported `Check(value, type)` makes the admitting piece hash the whole value twice: closed for info and open for the opening. No bridge exists (§8.14.5). Charge both.

**F9. Notes on the replay observer (trusted code, for G5).**
- `dependencies.rs` records edges only to facts concluded by rows.
- Rank-0 imports, store-derived digests, and `digest`-style rows consumed through `Digests` produce no edges. The cutter must add the store closure (which `cut/stores.rs` does) and any such hash rows itself.
- Missing edges cost only completeness, because replay of each piece decides.
- The observer is thread-local and never feeds a check. G5 should confirm that disabling it leaves `check` byte-identical.
- Exposing `normalize::certificate` from the trusted circuit crate is harmless. The F6 oracle must not reuse it to glue.

**F10. Where each negative test should run.**
- **Mismatched before openings:** feed L directly with a judgment import opened to the after root, to a stale root, and with a wrong sibling. The planner's own validation would otherwise catch these first.
- **Mutual assumption from E:** two piece K proofs that each import the other's export. Only the Link fails.
- **Interrupted jobs:**
  - kill during the certificate, K, L, J and Rearrange writes;
  - kill between persisting a piece and writing the plan.
  - In each case, check that `.partial-*` files are ignored and that a valid artifact is reused only after its statement check passes.
- **Conditional policy:**
  - a policy naming a judgment must fail to parse;
  - a strict layout with a judgment leaf, a mixed batch token, or a relabelled entry must fail.
- **A positive control, not a negative:** a mixed closed `E → M` prior proof must still verify.

### Requested DESIGN edits

- §7.5 and §7.8: mixed roots exist only after cutting and replay. Pieces resume from persisted files (F2). The recording budget is separate from the K budget (F1).
- §7.8: the plan's intermediate layout is separate from the published manifest. Add the Rearrange node and the export check for piece batches (F3, F5).
- §8.14 Publication: replace the two pruning fallbacks with the staged final prune (F4).
- §8.14 Cutting: restrict cuts to singleton plain admissions, state the assume-mode rule, and specify the independent glue oracle (F6, F7).
