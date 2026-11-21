# G5 independent review: judgment entries (3c49b83..e5f66f1, frozen at e5f66f1)

Reviewer: independent G5 sub-agent. I wrote none of the code. I reviewed by reading
only. I did not build or run any Rust code. I ran `git` and small Python scripts
over the repository and the hash vectors.

## Verdict

**No soundness finding.** I found no certificate or trace that the committed K,
Link/Join and native verifier would accept with a false statement from E. Every
boundary constraint I checked matches the specification, and replay agrees with K
at the certificate level for every boundary rule.

The findings are test gaps (T1–T4) and documentation discrepancies (D1–D6). The
semantic arguments in Q2, Q3, Q6 and Q7 rest on the paper catalog argument in
rules §4 and DESIGN §8.14.3. I spot-checked that argument rule by rule (Q6) but did
not prove it. I name the points where I am relying on it.

## Findings, by severity

### Soundness

None.

### Completeness / equivalence with the unsplit check

None new. These limits are known and documented, and I confirmed each in the code:

- **C-note 1.** The block exclusion is batch-wide. Judgment openings look up
  `BatchMode=1` (`crates/vlean-circuit/src/judgment.rs:117`). Admitted
  IND/CTOR/REC slots (`crates/vlean-circuit/src/store.rs:394-398`) and the two seal
  rules (`crates/vlean-circuit/src/rule.rs:34-36`) look up `BatchMode=0`. Any cut
  inside a block admission is therefore impossible, as decision 93 intends.
- **C-note 2.** Imports require every reached slot to be imported
  (`judgment.rs:29`, with bound 0). A cut whose operands mention a declaration
  admitted in the consuming batch has to be rescheduled after that declaration is
  published. This is equivalent modulo scheduling (DESIGN §8.14 "Binding and scope").
- **C-note 3.** Abs matches by exact id. A consumer that represents an imported
  operand with a structurally equal but different fvar id loses the derivation
  (`fvb(B) ≤ d` fails). This costs completeness only. The cutter handles it by
  preserving within-piece id sharing.

### Test gaps

These are constraints for which I found no semantic negative test that would fail
if the constraint were deleted. For each of them, only the inventory fingerprint
(`judgment_boundary_inventory_fingerprint`, `judgment-field-probes.txt`) and the
cell-probe residual table (`docs/reports/reviews/g2-boundary-behavior.md`) notice
the deletion. G2-independent-verification T2 already explained why neither counts as
deletion evidence. The constraints with deletion evidence are M1–M8
(`docs/reports/reviews/g2-dispositions.md:207-216`). I also count the bus-targeted
witness mutations whose assertion would flip on deletion: export provider lookup,
`JudgmentExport` leaf lookup, leaf `ExprHash` bridge, `DeclarationExportOccurrence`.

- **T1 (medium). Core computation inside the openings.** The relevant constraints
  are the `Compress` lookups that build FACT → ADDR_FACT → CORE
  (`crates/vlean-circuit/src/judgment.rs:105-115`) in all ten opening AIRs.
  - *Scenario if one is deleted:* a judgment-import opening provides
    `Check(l,r,0)` at `judgment.rs:120` while its `occurrence` core is a free column.
    The import row could then carry any core already present in the before root,
    for example a declaration core. The local premise would be justified by an
    unrelated leaf.
  - *Why no test catches it:* the only negatives with a claimed-versus-computed core
    mismatch (`declaration_and_judgment_core_domains` and the "judgment import core
    mismatch" cases in `crates/vlean-refcheck/tests/replay/judgment_boundary.rs`)
    stop in the witness builder (`crates/vlean-circuit/src/witness.rs`,
    `ensure!(computed == digest(*core)?)`). The parity harness then prints
    "boundary witness refusal" (`crates/vlean-circuit/src/tests/judgment_boundary.rs:128`)
    and never submits a trace to K. The `rebuilt_openings` mutations recompute a
    consistent core and target the inner lookups instead.
  - *Fix:* add a `build_with` mutation that overwrites `core.*` in the
    `judgment-import-1` row and the imports row (fold rebuilt as in
    "expression offset"). Assert a `Compress` imbalance. Add the analogous mutation
    for an export opening and its leaf.
- **T2 (low–medium). Kind equality and constant binding in the open-expression AIRs.**
  The constraints are `s.eq(node.kind, c(kind))` (`judgment.rs:18`) and the
  `Address`/`LevelsHash` records for CONST and PROJ (`judgment.rs:30,32`).
  - *Scenario if deleted:* an FVAR node could be hashed by the APP AIR over
    `(d as id, A)`. Its open digest would then be that of an application, so an
    imported fact about an application would bind to a variable. Deleting the
    Address record would leave constant identity free inside an operand.
  - *Why no test catches it:* the only negative touching OpenExprHash is "open
    digest". It rewrites the root record and is caught by the record lookup, not by
    these equations.
  - *Fix:* add a trace mutation that relabels one open row's AIR or kind, and one
    that changes a CONST row's address record, each with the record rebuilt.
- **T3 (low). Exports AIR single valid row is now load-bearing.** Uniqueness of the
  batch mode comes from the pre-existing `Transition: valid.next = 0` constraint
  (`crates/vlean-circuit/src/boundary.rs:254`) together with the provider at
  `boundary.rs:256`.
  - *Scenario if deleted:* two valid exports rows provide `BatchMode` 0 and 1, so a
    batch could mix block admission with judgment occurrences. Both rows can satisfy
    the same `ExportTree` lookup.
  - *Why no test catches it:* no judgment test submits a second exports row.
    (The exclusion is partly defence in depth, because rank bounds already keep
    provisional block slots out of operands. I did not establish that it is
    redundant.)
  - *Fix:* add a two-row exports trace with modes 0 and 1 alongside a seal row, and
    assert rejection on the transition equation.
- **T4 (low). Offset range checks on LvlLeq openings.** The constraint is
  `s.range` on `kl`/`kr` (`judgment.rs:82-85`).
  - *Why no test catches its deletion:* certificate widths (`natural`,
    `crates/vlean-cert/src/width.rs:23`) refuse first, so K is never exercised.
  - *Impact:* low. An out-of-range import is not derivable (rule offsets are
    range-checked scalars), so Link from E cannot discharge it.
  - *Fix:* add a trace mutation with `kl = 2^28`.
- **T-note.** The parity harness has two silent branches: "boundary width refusal"
  and "boundary witness refusal" (`judgment_boundary.rs:59-61,128`). The G2 gate says
  to "check that K ... refuses each local negative exactly when reference replay
  does" (`ROADMAP.md:292`). That is shown only for negatives that reach trace
  construction. Count and list the negatives that end on these two branches, and
  give each a K-level counterpart or a written disposition.

### Documentation

- **D1. A "User" row of Appendix A was altered.** Row 56 (`DESIGN.md:9449`,
  "User, 2026-11-18") had "(implementation hold superseded by row 92)" appended to
  its decision cell in commit 0159439. The user's own text is unchanged, but the
  brief asks that no User row be altered. Move the cross-reference to row 92 or to a
  note, or record the owner's approval.
- **D2. Security checklist item 7 is stale after decision 98.**
  `DESIGN.md:8981-8982` says "Check, Infer and Red providers must preserve
  transitive structural support". The sentence was added at G1 (aa80188). Since
  row 98, neither K nor replay checks this. It holds only for local catalog
  providers, as a corollary, and it is not checked for rank-zero imports in a
  conditional piece (DESIGN §8.14.5, rules §10). Reword it as a derived property
  of catalog derivations, not a checklist requirement.
- **D3. Vector README not updated.** `crates/vlean-hash/vectors/README.md`
  describes neither the `fvar` expression input nor the `judgment` case kind. Yet
  it says `check.py` is "an independent implementation, written from
  docs/hashing.md and this file only". `check.py` now implements both
  (`check.py` diff, `expr(..., opened)` and the `judgment` branch). Document the
  new inputs so that the independence claim holds.
- **D4. Stale count in the hashing.md header.** `docs/hashing.md:3-5` still says
  the implementations "agree on the 81 cases and 139 output fields". The file now
  has 86 cases, and DESIGN §8.14.1 reports 164 expected fields. Restate the totals.
- **D5 (pre-existing).** §8.11 says "valid rows come first" (`DESIGN.md:1476`).
  The imports AIR does not enforce that (`boundary.rs:18-25`), and the same
  paragraph's parenthesis says so. §10.2 still says "K has 201"
  (`DESIGN.md:2607`), but it has 224 at G2.
- **D6 (note).** §7.3 is byte-identical between 3c49b83 and e5f66f1 (checked by
  script). No other User row of Appendix A changed. The other edits there are new
  rows 92–98 and a new A.2 row 21.

## Answers to the ten questions

### 1. Boundary soundness (no hole found)

Bus semantics come from `crates/vlean-circuit/src/air.rs:556-563`. `provide` is a
LookupBus key whose multiplicity is free on active rows and forced to zero when
inactive (`air.rs:461-478`). `provide_once` is a receive with count = gate,
boolean (`air.rs:481-490`). `lookup` uses a boolean count (`air.rs:450-459`). All
three push signed counts on the same bus index. A looked-up message therefore needs
a provider row with that message, and for a fixed provider the two multisets must
be equal.

- **Imports.** Each live fold step (`boundary.rs:14-16`, gated by the original
  `g`) absorbs its core whichever branch is taken. The branch flag `j`
  (`boundary.rs:38-40`) selects:
  - for a judgment, the `JudgmentImport` lookup on `(remaining, core)`;
  - for a declaration, `DeclarationImportOccurrence`, `VerifiedImport` and
    `ImportCore` (`boundary.rs:46-49`).

  `remaining` strictly decreases over live rows (`boundary.rs:19-25`), so live
  positions are distinct. The only `JudgmentImport` provider is the fixed provider
  in the import opening (`judgment.rs:119`). Each rank-0 judgment fact
  (`judgment.rs:120`) therefore exists only alongside exactly one live fold
  position carrying its computed core, and Link opens that core against the before
  root (`crates/vlean-link/src/air.rs:241`, unchanged).

  Declaration cores cannot pass as judgments, or the reverse, without a
  `CORE`/`ADDR_x`/`INFO_x` collision. An imported slot (rank 0, `store.rs:386-389`)
  is consumed by exactly one declaration row.
- **Exports.** An export opening requires `0 < rank < 2^28` (`judgment.rs:73-75`).
  It looks up the exact local conclusion `[left,right,rank]` or
  `[left,kl,right,kr,rank]` on the kind's bus (`judgment.rs:122`). Rule conclusions
  are emitted only by ranked rules with rank > 0 (`rule.rs:67-71,206-215`), and
  import openings provide only rank 0. So an export cannot relay an import, and
  every exported fact is a local catalog conclusion.

  The leaf branch (`boundary.rs:277-295`) selects either a `JudgmentExport` lookup
  on `(index, core)` or a declaration slot occurrence plus `ExportCore`.
- **Bus arities agree.** Check/Infer/Red/DefEq carry 3 fields at every provider and
  consumer, and Leq carries 5. OpenExprHash is 10 = 1 + 1 + 8, and the
  occurrence buses carry 9.
- **Ranks.** Rank-zero imports are usable at any positive rank. No rule ties a
  judgment premise's rank to anything except the strict `<`. The only rank
  equalities are on constant facts (`rule.rs:1222,1283`, `projection.rs:41`,
  nested). Raising consumer ranks in the unsplit derivation therefore gives the
  same check.
- **Padding rows.** Every opening interaction is gated by `valid`, and so is every
  open-hash interaction. Multiplicity columns vanish when inactive.

### 2. Open terms (no hole found)

- **No route from open to closed digests.** Only OpenExprHash has a FVAR case
  (`judgment.rs:39-42`). ExprHash providers exclude FVAR
  (`lib.rs:117`, `hash_air.rs:6-57`), and so do BlockHash providers
  (`hash_air.rs:184`). Every ExprHash, BlockHash and Address consumer reads closed
  records, and OpenExprHash is read only by judgment openings and open-hash rows.
- **One-way bridge.** Leaves BVAR/SORT/NAT/STR consume ExprHash with `fvb=0`
  (`judgment.rs:23-27`). Compound nodes, closed or not, are recomputed openly with
  the same tag layout as closed hashing (`hash_air.rs:13-54`). An open digest
  therefore equals a closed digest only when the term is structurally closed.
- **Encoding.** An fvar hashes as `H(27,d)` followed by the open digest of its own
  store row's type (`judgment.rs:40-41`). The store enforces `lbr(A)=0`,
  `fvb(A) ≤ d`, `A < id` and a range-checked d (`store.rs:165-172`).
- **Equal digests mean equal structure.** Two different open terms with equal
  digests require a compression collision, since tags 16–27 are distinct and
  arities are fixed by the header.
- **Row-94 attempt.** I looked for places where "what a variable stands for"
  depends on more than its (level, structural type) key. I considered three:
  - let-fvars carrying values: there are none, because let is substituted and an
    FVAR row has z = 0 (`store.rs:152-158`);
  - admission locals: block admissions are excluded; quotient locals are plain
    typed variables;
  - id-based negative tests (Contains, TemplateAbsent, Occurs, LocalsAfter): all
    are inside block admission.

  In the remaining rules a mismatched id only costs completeness (C-note 3). I also
  tried same-key sibling binders (`λ(a:A). (λ(b:A). b) a`, where b may be opened at
  a's level). The consumer must close over its own exact id, and a duplicate at that
  level fails `fvb ≤ d` (`rules.md` §4 "Context extension", item 3).

  Vacuous fvars with non-type carried types (Check-fvar accepts them) can only be
  eliminated by Abs of a checked binder of the same key. They therefore cannot
  reach a closed admission premise.

  Result: no unsound consequence.

### 3. Derivability, universe parameters, dropping

- **Every export is a local catalog conclusion** (Q1). Its context is part of the
  digest through carried types, recursively.
- **Universe parameters** are positional and appear only as ordinary level
  encodings, with no count in the judgment. Names never enter. An entry derived
  for declaration D1 (u1 parameters) imported into D2 (u2 parameters) is read
  under rules §6 "check-sort": interpret at a count covering every premise, then
  specialize only the closed admission (`instL`). Admission still checks
  `lpb ≤ u` on the complete stored type and value (`store.rs:121-126`,
  rules §9 adm-*).

  Valid Check/Infer/Red do not raise lpb above that of their subject. The
  argument is the same as the fv-support argument in Q6, and here too I rely on
  the paper catalog argument. Unsplit and split derivations therefore see the same
  parameter range.
- **Derivation-internal slots** are not required to be public: only operand
  slots are bound. This is sound because validity is existential over a basis of
  valid interfaces, and producer-local admissions are valid by the producer's own
  batch implication (DESIGN §5.2, §8.14.3).
- **Dropping entries** is enforced only by the strict publication check, which
  rebuilds the entire after root from declaration entries checked against the
  consumer's export (`crates/vlean-verify/src/publication.rs:14-21,96-170`). It
  runs together with a proof from E (`publication.rs:173-184`).

  Under R1, a leftover judgment leaf in a non-strict root is still a valid
  (derivable) entry. The default verifier proves membership of a declaration
  opening only, and its assumption trees cannot contain judgments
  (`crates/vlean-verify/src/lib.rs:37-43`). Nothing unsound follows.

### 4. Parity between replay and K (no material difference)

Rule by rule:

- **Block exclusion:** `crates/vlean-refcheck/src/boundary.rs:21-46` against the
  K mode lookups. Same predicate.
- **Import slot scope:** `digest.rs:85-120` (imported slot, and admitted only when
  `q < rank`) against `judgment.rs:29` with bounds `0` / `rank−1`
  (`judgment.rs:94`).
- **Loose bound variables:** `lbr=0` is required at both roots (`digest.rs:92-95`
  against `judgment.rs:95-98`).
- **Offsets:** zero for kinds 1–4 (`boundary.rs:211-215`, plus `hash::judgment`
  refusing in the witness, against constants in K). kl/kr are 28-bit
  (`width.rs:23` against `judgment.rs:82-85`).
- **Export provider:** positive rank and an exact provider (`ranked.rs` diff,
  `derived_judgment`) against `judgment.rs:73-75,122`.
- **Occurrences:** one import opening per imported slot and one export per
  selected slot (`boundary.rs:47-72`) against fixed providers (`store.rs:389,392`).
- **Cores:** replay compares the import core with its computed value. K computes
  the core and the fold must match.

The only differences are where a certificate is refused, not what is accepted.
Width and witness refusals precede the AIR, which is the source of T-note. The
mode flag is a free K witness when no judgments are present; replay has no
counterpart, and acceptance is the same.

### 5. Accumulator and verifier

- **Strict roots** contain no judgment leaf: every strict leaf must match a
  declaration's interpreted (address, info) (`publication.rs:14-21`,
  `crates/vlean-verify/src/export.rs` `check_interface`).
- **Judgment leaves and declaration imports:** a judgment leaf cannot satisfy a
  declaration import without a tag collision. Every K import, of either kind, is
  absorbed into the `imports` fold, and Link opens each against the before root
  (unchanged L; §7.4(b)).
- **Keys:** Link's K pin is produced by K's keygen (`vlean-link/src/lib.rs:197`).
  Join's `verify_root` compares generated pins. `judgment_boundary_production_key_pins`
  (`crates/vlean-join/src/tests.rs:718-742`) matches `docs/reports/g3-keys.json`.
  The verifier regenerates its keys from source (`Verifier::local`); this is
  pre-existing design.
- **Untrusted input:** nothing trusted takes labels, indices or order from the
  planner without recomputing them. The manifest's names, batches and subtrees are
  all recomputed into roots and checked against the policy and the proof.
  `check_import_agreement` (`vlean-plan/src/cut.rs:112`) is planner-only.

### 6. Removed support check (row 98): no counterexample

A valid import is derivable, so support inclusion holds for it by the catalog
induction. Spot-checks:

- check-app/let/proj and infer-*;
- red-delta/beta/zeta/iota/iota-k/iota-eta/proj/nat/quot/string;
- check-fvar, which reads the carried type, which is in the support.

An invalid import makes the piece conditional, and Link must discharge it from E.
Even an extra stray variable in an imported Infer only weakens the conclusion's
context, and the consumer's Abs still rejects any stray variable at the binder
level. The removal therefore makes nothing unsound. The argument relies on
rules §4's inclusion claim, which I did not prove for the full catalog.

### 7. Mixed nested-recursor interfaces (row 96)

The planner assertion is needed for completeness and representation only. A
hand-built plan that violates it must open both interfaces against the before root.
From E, each is then a valid declaration core whose facts are sound for the one
real declaration (§5.1 item 2). The local-witness catalog induction (§8.14.3)
gives the semantic conclusion. Without judgments, a single batch can already import
two slots with one address and different infos: replay's duplicate check is per
slot (`refcheck/src/boundary.rs:50-58`). The case is therefore not new. I found
no accepted false statement.

### 8. Hashing

Tags 27/57/73/90 are new and previously reserved (`vlean-hash/src/lib.rs` diff).
Headers and arities agree in all three places:

- `docs/hashing.md` §4.1;
- `hash::expr_fvar` / `hash::judgment` (`lib.rs` diff);
- the circuit (`judgment.rs:41,105-115`);
- `check.py` (`obj(27,[d],[...])`, `obj(90,[code,kl,kr],[l,r])`, `obj(57)`, `obj(73)`).

The open layouts equal the closed ones for every non-fvar constructor
(`hash_air.rs:13-54`). Kind 5 uses ordinary level digests, kinds 1–4 use open
expression digests, and the kind sits in the header. INFO_FACT and the empty
AXSET are constants. Domain counts R−1, 1, 1 and 4+R² match the range checks.

### 9. Tests

See T1–T4 and T-note. Behavioural deletion evidence exists for M1–M8. Bus-targeted
witness mutations would also fail on deletion of:

- the export provider lookup;
- the leaf `JudgmentExport` lookup;
- the leaf ExprHash bridge;
- `DeclarationExportOccurrence`.

### 10. Documents

See D1–D6. I checked the following §8.14.5 claims against the code and found
them accurate: bounds, bridge leaves, fixed and variable multiplicities, and mode
lookups.

## Examined and found sound

- `judgment.rs` in full.
- The judgment changes in `boundary.rs` (`imports_air`, `exports_air`,
  `export_leaf`) and in `slot_air`.
- The seal mode lookups.
- `air.rs` bus semantics.
- Store FVAR attributes.
- Closed hash providers.
- Rule rank discipline and conclusion lbr.
- Replay `boundary.rs`, `digest.rs` (open traversal), the `ranked.rs`
  boundary facts and `dependencies.rs`. The observer is inert unless activated by
  the cutter, though it can panic only under observation.
- Cert boundary and width handling.
- The hash library and Python vectors.
- The verifier `publication.rs`, `main.rs` and `lib.rs` (assumption trees).
- The DESIGN §7.3 diff and the Appendix A diff.

## Not examined

- Link and Join AIR internals beyond the import message. They are unchanged, and
  I relied on the B1/B2 reviews.
- The planner/cutter correctness in `vlean-plan`, `vlean-trace` and the witness
  generator, all untrusted, beyond checking that no trusted code consumes them.
- Per-rule catalog soundness, including the full support and lpb inclusion
  induction, which I only spot-checked.
- Orphan block-stage rows without an admitted slot in a mode-1 batch: DESIGN
  §8.14.5 says the seal and slot lookups cover them, and I did not verify it.
- LogUp soundness margins.
- Poseidon2 binding (§7.4 assumptions).
- The G4 count and its reproduction.
- Anything that requires building or running tests.
