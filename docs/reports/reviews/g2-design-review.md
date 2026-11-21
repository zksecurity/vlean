## G2 pair review: K boundary AIR design (checkout /root/vlean at 6ffce7c)

**Scope.** I read DESIGN §8.14 (including .1–.4), §12, the judgment sections of docs/rules.md (§4, §4.1 and the boundary rows), the native boundary replay (`vlean-refcheck/src/boundary.rs`, `digest.rs::judgment_operand`, `ranked.rs`) and the circuit source (`boundary.rs`, `store.rs`, `hash_air.rs`, `axiom.rs`, `rule.rs`, `air.rs`, `groups.rs`). While I was reviewing, the working tree picked up an uncommitted implementation of this design: `judgment.rs`, plus edits to `boundary.rs`, `store.rs`, `rule.rs`, `witness.rs` and `air.rs`. Several files changed again mid-review. Where the design leaves a choice open, I comment on that work-in-progress as it stood when I last read it. I made no builds and no tracked edits.

### Verdict

I found no soundness counterexample. That covers the rank cases and the representation cases listed below. There are two substantive items: a replay-parity gap that the proposal as written does not address (F1), and a choice in how slot availability is threaded (F2). The rest are robustness, cost and test-discipline points.

### Findings, most important first

**F1. Structural support inclusion: a parity gap in the proposal; the work-in-progress closes it at a cost the owner must decide.**
- Replay rejects Check, Infer and Red exports whose right-hand support is not contained in the left-hand support (`boundary.rs:judgment_core`, `check_support = rank > 0`). It does not check imports. The design as summarised has no such check in K.
- **Counterexample (parity only):**
  - Import `Infer(f, Π(_:A). y) @0`, where `y` is an fvar outside the support of `f`.
  - Local `infer-app` with `F = P` makes the Red premise optional. It concludes `Infer(f a, y) @1`.
  - Export it. Replay refuses ("judgment result introduces a free variable"). A K without a support check accepts.
- **Not unsound.** rules §4.1 says the support invariant is unconditional, so the import is underivable under decision 95 and cannot be discharged from E. It still breaks the G2 gate "refuses … exactly when reference replay does".
- **What the work-in-progress does.** It adds a support set to every OpenExprHash record and reuses the axiom-set store:
  - an FVAR node is `AxiomSingleton(open digest) ∪` the support of its type;
  - other nodes take the union of their children, and CONST/BVAR/SORT/NAT/STR take set 0;
  - Check, Infer and Red exports require `AxiomUnion(ls, ls, rs, 0)`, which means `rs ⊆ ls`.
- **Checked equivalent to native.** The keys are the same: open fvar digests, followed through carried types. The kinds are the same (1–3), only exports are checked, and DefEq and LvlLeq are excluded. `union_air` enforces exact union over canonical sorted sets, so the containment test is correct. Mixing support sets with axiom sets in one id space is safe under binding: the element domains are tag-separated, and no axiom-attribute path can take a support id.
- **Cost risk.** The cost is roughly the sum of support sizes over nodes, and quadratic for application spines over distinct locals. Both the subset walks and the AxiomPrefix rows grow that way. It must be measured.
- **Owner decision:**
  - (a) keep the support check in K and measure it; or
  - (b) drop it from both K and replay (keeping it only as a cutter diagnostic), citing §4.1; or
  - (c) keep it in replay only and restate the gate as one-sided, with this case as a named fixture.
- Recommendation: (a) if the measured overhead is small; otherwise (b).

**F2. Thread the rank bound monotonically, not as an exact top-down value.**
- If each node carried an exact top-down bound, a node shared by openings with different provider ranks would need one row per distinct bound.
- The work-in-progress does it correctly: OpenExprHash publishes `(id, bound, support, digest)` with `bound` range-checked, `slot.rank ≤ bound` at CONST and PROJ owners, and `child.bound ≤ parent.bound` on every child, including the carried type at FVAR.
- **Soundness:**
  - Import: the top bound is 0, so every reached slot has rank 0, which by the slot store means `Imported`, which means a declaration import opening absorbed in the same fold.
  - Export: the top bound is `q − 1` with `q > 0` range-checked, so every reached slot has rank below `q` and, by the slot store, `Admitted(id, rank)`. That is provided only by completed point or quotient admissions in this mode.
  - Over-stating a bound only hurts the prover.
  - This matches native exactly: imported, or admitted with `q < rank` and `facts.admitted`.
- The witness should set each bound to the exact maximum slot rank below the node, so one row per node is always enough.

**F3. Block exclusion: matches the replay predicate; recommend a belt-and-braces lookup.**
- **Provider.** The required single-valid-row exports AIR (first row valid, every later row invalid) provides `BatchMode(m)`. Only one value can satisfy all lookups, and its absence would only cause refusal.
- **Consumers:**
  - every judgment opening looks up `BatchMode(1)`;
  - the slot store looks up `BatchMode(0)` for admitted (rank > 0) IND, CTOR and REC slots;
  - `adm-family-block` and `adm-nested-block` look up `BatchMode(0)`.
- This is exactly replay's predicate: an admitted block-member slot, or one of those two rules.
- **Coverage.** Direct, empty and staged admissions are caught through their admitted slots, because every publishing path pins `slot.rank = rank` (checked in `publish_inductive_member` and the point and quotient admissions). Orphan provisional rows are covered by checklist item 13 (chains to a seal).
- **Recommendation:** add the `BatchMode(0)` lookup to every block-admission AIR (`adm-empty`, `adm-direct`, `adm-direct-prop`, `adm-family-type`, `adm-family`, `direct-start` and the nested publish rows) instead of relying on item 13 transitively. It costs one lookup per row and the selector-group rules permit it.
- Quotient admissions are correctly exempt: the Eq type must be imported at rank 0 in a judgment batch.

**F4. Occurrence linkage: the import direction is soundness-critical; make sure it stays a permutation.**
- An opening with no absorbed core would inject an unlisted rank-0 assumption. That would be unsound.
- The work-in-progress pairs them correctly:
  - the imports row looks up `JudgmentImport(remaining, core)` with count `g·judgment`;
  - the opening calls `provide_once` (fixed provider, weight 1).
  - `remaining` strictly decreases on valid rows, so the key is unique. Multiset equality then gives a bijection between openings and absorbed judgment occurrences.
- Do not turn this into a free provider.
- Declaration rows keep `VerifiedImport` and `ImportCore` gated by `g − j`, so judgment rows provide no `ImportCore`.
- Exports: a free provider of `JudgmentExport(index, core)`, consumed by the selected leaf, is enough. An unused opening only adds constraints.
- Domain separation (address tag 57 versus `ADDR_*`) stops either kind of row from being satisfied by the other kind of opening without a collision.

**F5. Refusals by the witness generator are not AIR refusals.**
- Several malformed records are refused before any constraint runs:
  - `ensure!(computed == core)`;
  - the missing-provider check in `traces()`;
  - a nonzero `kl` on kinds 1–4, where the constant-0 header makes the leaf lookup miss.
- The G2 mutation tests ("reject each bad local binding even with recomputed hashes") must mutate the trace after witness generation and show that constraints or bus balance fail. Otherwise they test only the untrusted filler.

**F6. AIR inventory.**
- The work-in-progress adds 11 open-hash AIRs and 10 opening AIRs (5 kinds × 2 directions). That is 21 more AIRs, against `AIR_TARGET = 203` and the recursion verifier's limit of 256.
- The proposal called for a one-hot kind. Either implement that (2 opening AIRs, with one-hot selectors constrained boolean and summing to `valid`) or put these row-local AIRs into selector groups under §8.13 and checklist item 15.
- Run the inventory and recursion-acceptance tests. Changing `AIR_TARGET` is a decision for the owner.

**F7. Address lookup (optional simplification).** Every Address provider sets the digest equal to `slot.address` and pins the rank: import opening, point admission, quotient admission and `publish_inductive_member`. So `Address(x)` is functionally equal to `owner.address`. Reading the slot's own field in OpenExprHash would save a lookup and remove the dependence on the full provider set. Either way the result is the same as the closed hash.

**F8. Wording of "no bridge".** The work-in-progress hashes BVAR, SORT, NAT and STR leaves by consuming the closed `ExprHash`. This is safe: those leaves contain no slot and no fvar, and digests only flow from closed to open. Nothing ever provides `ExprHash` from an open row, so every closed use site (import type and value binding, admission export, BlockHash, REC_RULE right-hand side, nested recipes) still has no fvar provider. §8.14 and the code comment should say "no bridge at any node that can contain a slot or fvar", and G2 should record the separate closed and open row costs.

**F9. Existing parity gaps (soundness-neutral).** Replay rejects a duplicate declaration import opening for one slot, and a duplicate declaration export slot. K appears to accept both: two imports rows can share one `VerifiedImport`, and two leaves can share one `ExportCore`. Either add fixtures and accept that K is more permissive here, or exclude these cases from the parity gate explicitly.

### Searched for counterexamples, none found

**Rank cases:**
- **Admitted slot relative to the provider rank:** below is accepted; at and above are refused (strict inequality). This holds inside closed subtrees too, because there is no bridge.
- **Re-exporting an import:** rank 0 cannot be re-exported, since `q > 0` is required and import openings provide only at 0.
- **Import naming a local admission:** an imported judgment that mentions a locally admitted slot, including the declaration being admitted, is refused because the bound is 0.
- **Constants used but absent from the operands:** these are bound by the ordinary premise-rank discipline inside the producer, and validity under decision 95 does not need them published.
- **A rank-0 fact feeding a block rule:** this is impossible, because block batches have mode 0.
- **Consumers of the five fact buses:** all of them go through `premise` or `optional` (`q < rank`, provider rank range-checked). I found no consumer at the same rank or a fixed rank.
- **LvlLeq:** offsets are range-checked to 28 bits, matching the native width check. The `ku + 1` premise arithmetic cannot wrap.

**Representation cases:**
- **Equal structure, different ids:** duplicate fvar ids or type rows with equal structure give the same open digest, and support keys are structural.
- **FVAR fields:** the level and carried type come from the store row itself (`lbr(A) = 0` and `fvb(A) ≤ d` are enforced by the store).
- **Operand kinds:** separate Expr and Level records separate expression operands from level operands. `lbr = 0` is enforced on expression operands.
- **Closed nodes:** open and closed digests agree on closed nodes, with the same tags and child order (including LET).
- **Header and core layout:** `FACT(k, kl, kr; L, R)`, `ADDR_FACT`, the constant `INFO_FACT` and the empty axiom set match §8.14.
- **Projection owners:** they must be IND, so in judgment mode they are always imported.

### Multiplicities and interactions (checked against checklist items 1, 2, 6, 13 and 14)

- **Lookup counts** are boolean: `g`, `g·judgment` and `g − j`.
- **Providers** use dedicated Mult columns with a row-local active flag.
- **Fixed provider** (`JudgmentImport`): boolean, weight 1, paired with weight-1 lookups.
- **Flags:** the `judgment` and mode flags are constrained boolean under `g`.
- **Range checks:** ranks and bounds are range-checked before any comparison. The opening's `pos` is bound by the lookup to a range-checked `remaining` or leaf index.
- **Message width:** OpenExprHash messages have 12 fields, below 127.
- **Degree:** within 3.

### Public statement and keys

- The public values are unchanged: import fold and export root. `IMPORTS_AIR = 2` and `EXPORTS_AIR = 3` keep their indices, because the new specs are inserted after them.
- Declaration-only certificates carry `judgment = 0`. Their statement is unchanged, but the K key is new.
- L and J logic is unchanged. The K key, the recursive pins and the fit must all be regenerated.
- Under decision 82, S2 and S3 proofs cannot be children in a G2 tree.
- Strict publication still refuses any judgment leaf.

### Tests to add beyond the ROADMAP list

- the F1 fixture (whichever policy the owner picks);
- trace-level mutation of:
  - the `bound` of an open-hash row;
  - the `support` of an open-hash row;
  - `remaining` or `pos`;
  - the mode cell;
  - an opening with no import row;
- a node shared by an import and an export operand;
- a mixed batch with a quotient admission;
- a batch whose block admission has a judgment opening row that no leaf or import row consumes (mode conflict, so it must be refused);
- duplicate judgment imports at two positions (must pass).
