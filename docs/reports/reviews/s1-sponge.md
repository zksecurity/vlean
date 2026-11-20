# Independent review of S1 (hashing v3, decision 83)

**Reviewer:** Claude Opus 5.5, acting as the independent review sub-agent. I had no earlier context and worked read-only.
**Range reviewed:** `2390271..345b4ed`, the 52 S1 commits from `53cee13` to `345b4ed`. I left out `11defe9`, `e555afc` and `29d2936`, which belong to other work.
**Checkout note:** the worktree HEAD is `10b23e0` ("Admit whole inductive blocks in a shared batch recording"), one commit after `345b4ed`. It changes only `crates/vlean-trace/src/certificate.rs`. I reviewed S1 as of `345b4ed` and did not review `10b23e0`.

## Verdict

- **I found no way for an invalid statement to be accepted.** None of the AIRs I read lets a prover start a fold from a free value. None lets a prover stop a fold before the length its header fixes, or authenticate a header without absorbing the full payload. For every variable-length object, the payload length is tied to a header field inside the circuit. The link binds the import count and opens every export leaf from H(81).
- **All findings concern documentation or test coverage.** The most important one (F1): the 2^98.3 figure behind decision 87 depends on an unjustified choice of M = 2^16. The normative text does not give the 2^92.3 figure for K's actual range check.
- **I recomputed every hash figure I was asked to check.** The Poseidon2 known-answer vectors and 41 committed vector fields reproduce exactly. The header census figures, the key pins and the column budgets also reproduce.

---

## Findings, ranked by severity

### F1 (medium, documentation): the 2^98.3 recursor estimate rests on an unexplained M = 2^16

**Where:** `docs/hashing.md:89-100`, `DESIGN.md:559-571` (section 7.4, "Recursor imports"), Appendix A row 87, and `DESIGN.md:7454-7466` (question 20).

**What the documents say.** The normative text and section 7.4 state that the pair scale N/(h·√M) "is about 2^98.3 for M=2^16". Neither says why M = 2^16. Only question 20 adds that "the scalar-domain figure for M=2^28 is 2^92.3 before trace limits".

**What K actually allows.** K range-checks `numRules` to R = 2^28 (`Spec::range`, `air.rs:497`). The rule-chain index is range-checked to the same bound (`boundary.rs:203`). DESIGN line 1409 lets a hot table be split into identical copies, so trace height does not obviously cap M below 2^28. An attacker picks M by how large a rule chain they are willing to prove:

| M | Pair scale |
|---|---|
| 2^16 | 2^98.3 |
| 2^24 | 2^94.3 |
| 2^28 | 2^92.3 |

**Why it matters.** The owner's acceptance in row 87 ("fine 2^98") and the brief for this review both quote 2^98.3 as the estimate. That figure is the most favourable of these values, and it rests on an M that nothing in K enforces.

**Smaller points:**
- One expected pair needs q ≈ √2·N/(h√M), so the "scale" understates the work by half a bit. This is negligible and errs on the conservative side.
- For an info anchored by an honest admission, the ideal-model cost of a targeted second opening is N/h ≈ 2^106.3. The cost per query does not improve with many targets or by inverting at intermediate rule-chain states. The documents give the 2^−106.3 fraction but never state this as the anchored-case cost. Stating it would make the contrast with the 2^92.3–98.3 local-pair figure explicit.

**Suggested fix (documentation only):** state in `docs/hashing.md` section 2 and in section 7.4 that M = 2^16 is an assumed restriction, give 2^92.3 for K's range check, and give 2^106.3 for the anchored case.

**Confidence:** high in the arithmetic (recomputed below), and high that the text omits these figures.

### F2 (low, documentation): one row of the S1 revision table in `docs/rules.md` holds the wrong content

**Where:** `docs/rules.md:443`, the "Hash-opening revisions for decision 83 (S1)" table.

**What is wrong.** The `adm-nested-block` row contains the catalogue entry instead of a hash-premise comparison. Its "v2 hash premise" column holds the field list, the "S1 hash premise" column holds the conclusion, and the "Meaning" column holds the premises. It duplicates line 3153. The corresponding row in DESIGN section 10.18 is correct: "Start publication at zero and wrap the final spec chain… / Start at the full original block header and compare the terminal publication state directly with the earlier root."

**Impact:** a reader of the rule catalogue cannot see how this rule's hash premise changed. The circuit and the reference checker are not affected.

**Confidence:** confirmed.

### F3 (low, notation): DESIGN and the hashing spec use "P" for different things

**Where:** `DESIGN.md:450` (section 7.1) and question 22 versus `docs/hashing.md` section 1.

DESIGN section 7.1 writes `core = P(P(P(H(81), address), …))`, using P for the 8-limb compression. `docs/hashing.md` section 1 defines P as the full width-16 permutation and writes `compress` for the truncation. Section 7.1 cites the hashing spec's notation explicitly, so the clash can mislead a reader working from both documents.

**Confidence:** confirmed.

### F4 (informational, test coverage): the link has no dedicated must-reject case for the zero-import seed

The link AIR does constrain the first row of a zero-import batch to `import_fold([])` (`vlean-link/src/air.rs`, `ImportAir`, `when_first_row().when(a.end)`). The independent oracle (`tests/audit.rs:127`) reproduces that equation numerically, and K has the case "nonzero count on an empty import fold" (`vlean-circuit/src/tests.rs:1694`). Still, no `negative/local.rs` test perturbs that seed in L, for example by substituting H(87,0) or the v2 ZERO.

DESIGN section 10.18 says the kernel and link must-reject cases cover "count transitions", which holds for K and for L's continuity and termination (`import_total_agrees_with_every_item_and_the_end_index`). The L empty-seed case is covered only through the oracle.

### F5 (informational, records): the status of pre-S1 proofs is left implicit

DESIGN section 10.18 and question 20 describe both v2 findings accurately (details under item 7 below), and say that neither yielded a false theorem or proof. They do not say in one place what this means for proofs pinned to v2 keys: for B4/B5 publications, the axiom-set ambiguity is harmless under a native allowlist, while Nat-literal binding at 22 or more digits rested on an assumption that is now known to fail at about 2^110.5 work in the ideal model. A reader can infer this from the stale-file inventory ("check before reuse") together with question 20. A one-sentence statement would remove the inference.

### F6 (informational, records): "independent" reviews are from the same model family

DESIGN section 10.18 labels the specification and circuit reviews "Independent … (Claude Opus 5.5)". They were the worker's pair reviews, from the same model family as the worker and as this review. That is stated accurately ("by whom"). "Independent" should be read as separate from the authoring agent, not as a different model family.

---

## Item-by-item results

### 1. Specification (`docs/hashing.md` v3)

**Construction.** The sponge (S_0 = H, S_i = compress(S_(i−1), D_i), and compress(H, ZERO) for k = 0) is stated completely. It is applied consistently to:
- every tag;
- the core (3 absorptions);
- the leaf;
- the node (H(83), left, right);
- the export tree (H(85));
- the import fold (H(87,n), with ZERO for n = 0, one absorption per occurrence);
- packed sequences (6 inline values, then blocks of 8 after any prefix digests, zero-padded);
- lists (the length is in the header).

**Every header fixes its payload length.** I checked each tag in the circuit:

| Object | How K ties the length to the header |
|---|---|
| Level list | The chain key carries `total`; the terminal requires total = len. |
| Axiom set | The prefix starts at H(80, len) and the terminal is at index len; (set, index) is unique through `pair_sequence`. |
| Nat and String literals | The header carries count and the 6 inline values; chunk rows advance by exactly 8 and end at count. |
| ADDR_BLOCK | The prefix index runs from 0 to count. |
| IND_SPEC | numCtors comes from the ctors array, or is carried to a terminal with j = nctors. |
| INFO_REC | numRules is bound to the terminal chain index. |
| IMPORTS | The header count equals the number of live rows. |

Since equal headers imply equal arity, a completed object cannot be a proper prefix of another object with the same header.

**Binding argument.** The argument is correct as far as it goes, and it states its limits plainly:
- identical final inputs peel off a common suffix;
- differing reachable inputs need a collision;
- a header hit by an intermediate state is named explicitly as not excluded;
- binding of completed openings of concrete Poseidon2 is called an assumption, which the backend security calculator does not measure.

I found no unstated assumption. The text is terse, and F1 concerns the figure it gives.

**Header census.** I recomputed it in Python with N = p^8 (log2 N = 247.26), R = 2^28, B = 2^30, d = 2^24, c = 0x110000 − 0x800:

| Header domain | Recomputed (log2 of fraction) | Stated |
|---|---|---|
| INFO_REC in K, 2R^6/N | −78.26 | −78.3 |
| Native INFO_REC | −66.26 | −66.3 |
| INFO_REC at a fixed count, 2R^5/N | −106.26 | −106.3 |
| EXPR_NAT in K, F(R,d,true) | −75.26 | −75.3 |
| EXPR_NAT at a fixed block count, 8d^6/N | −100.26 | −100.3 |
| Native Nat | −73.26 | −73.3 |
| EXPR_STR in K | −98.75 | −98.7 |
| EXPR_STR at a fixed block count | −123.75 | −123.7 |
| Native String | −96.75 | −96.7 |
| v2 Nat digit domain, (2^24/p)^16 | −110.51 | −110.5 |
| Birthday bound, √N | 123.63 | about 2^124 |

The pair scale is 98.26 for M = 2^16 (as stated) and 92.26 for M = 2^28 (stated only in question 20; see F1).

Two further checks against the code: R = 2^28 matches `Spec::range` (a 16-bit low half, plus a high half whose value times 16 also fits in 16 bits). The per-tag counts R−1, R, R²(R−1), R²+2R, 2R⁴, R³ and 2R⁶ match the field roles.

**Why INFO_REC is singled out.** I also checked whether any other header admits a cheaper pair attack in the ideal model:
- **EXPR_NAT:** the free second half must also be a digit block, a further factor of 2^−55.3, so the pair scale is far above 2^100.
- **INFO_IND (2R⁴ headers, arity 1):** about 2^134.
- **ADDR_BLOCK with opaque specs:** about 2^177.

INFO_REC is therefore correctly identified as the outlier, because its type digest and rule items can stay opaque at an import.

### 2. Does the code compute what the specification says?

`vlean-hash` (`hash`, `hash_packed`, `import_fold`, `node`, `export_node`, `block_address_from_specs`, `recursor_info`) matches the specification text. I wrote my own implementation, separate from `check.py`: it parses the round constants from `p3-baby-bear-0.4.3/src/poseidon2.rs` and implements the specification directly. It reproduced:
- `permutation_iota` and `compress_iota`;
- levels and level lists;
- `nat_0` and `nat_15_digits_min` (two blocks);
- `str_7`, `str_15`, `str_unicode` and `str_empty`;
- `name_long` and `name_num`;
- `thm` (address and info);
- `axset_empty` and `axset_unsorted_dup`;
- `core_thm` and `leaf_thm`;
- `imports_0`, `imports_1` and `imports_2` (the last with a repeated core);
- `leaf_tree_0` to `leaf_tree_5` and `export_tree_0` to `export_tree_5`;
- `evenodd` (block, one constructor address, one recursor address), recomputed from its spec fields.

Every one of these matched. There are 81 cases and 139 output fields, as stated.

### 3. K circuit

| AIR | Start | Continuation and termination |
|---|---|---|
| `imports_air` (`boundary.rs:7`) | First `prev` = H(87, remaining), corrected by a constant to `import_fold([])` when remaining = 0 | `remaining` is range-checked on every row, decreases by g, and equals g on the last row, so the header count equals the number of live rows. Each live row looks up `VerifiedImport`, and each opening looks up `ImportCore`. |
| `import_opening` and `recursor_chain` (`boundary.rs:44`, `:203`) | Seed = compress(H(70, all 7 fields), type) | Index 0 equals the seed; each step looks up index−1 with the same seed. The opening demands index = numRules. `provide_once` forces each chain to end at an opening. |
| `block_spec_prefix` (`hash_air.rs:95`) | Base at index 0 is H(52,u,params,count) | The range-checked index decreases on lookup. `block-type` demands index = count and range-checks u, params and count. |
| `level_list` (`hash_air.rs:127`) | The nil row equals H(6,total); the empty terminal equals the constant | The key is (prefix, total); `LevelsHash` is provided only where total = len. |
| `axiom-set-prefix` (`axiom.rs:54`) | Index 1 starts from H(80,len), with len taken from the set record | Strict order; the terminal is at len. Membership is provided only by rows on the unique chain. |
| `literal_hash` and `literal_chunk` (`literal.rs:58`, `:126`) | The header is built from count and 6 range-checked inline values; when count ≤ 6 the digest is compress(H, ZERO) | The full header is carried in every chunk key; the base requires previous = header; non-final chunks have end = start+8; the final chunk ends at count; digits outside the count are zero; the top Nat digit is nonzero; code points are scalar values. |
| Direct, family and nested admissions | IND_SPEC and INFO_REC seeds carry every header field, including K | Each terminal checks the same counts and flags the seed used (`hash-k`, `nctors`, `count`, `nminors` in the bus keys). |

- **Axiom-set members** are now bound by the header-first sponge. Every `AxiomMember` row lies on the single (set, index) chain that is hashed.
- **Literal blocks** are bound because both the header and the start of the chain are fixed.
- **No remaining v2 construction:** I searched `vlean-circuit` for leftover header-last or chain-from-ZERO code and found none. Every call to `.compress` continues from a header or an earlier state, and every call to `tagged` starts at its header.

### 4. Changed kernel rules

For each rule in the table of section 10.18, I compared the circuit (`rule/inductive.rs`, `rule/family.rs`, `rule/nested.rs`, `rule/nested/publish.rs`) with the reference checker (`refcheck/structural.rs`, `ranked/nested/{spec,publish}.rs`) and the tracer/witness (`hash_witness.rs`, `trace/certificate.rs`).

**Unchanged:** the Lean judgments, conclusions (`IndData`, `RecData`, `RecK`, `CtorData`, `ExportCore`, `BlockType`) and side conditions. Only the digest witnesses changed.

**The new witnesses authenticate what the old ones did, and the header binds more fields than before:**
- The direct admission binds K at the start of the prefix, and the terminal enforces K.
- The family member seeds its streams with its own nctors, k, count and nminors, and publishes the terminal state.
- The nested original and auxiliary recursors seed with the sealed count, and `j = nctors` is enforced at the terminal.

**The three implementations agree.** The reference checker checks `len(specs) = count`. The tracer fix in `787ac90` makes the tracer read numMotives from `copy.types`, which matches what the AIR binds through the maps context.

**Can a reference reuse the opening of a different block? No.**
- Prefix rows are keyed by (u, params, count, index, state). Two blocks share a row only where their prefix states are identical.
- A `block-type` row's root must be the terminal state at index count. It is then checked as `ADDR_MEMBER[0,i,0]; root` against the slot's address.
- Reusing another block's opening would therefore need a collision on member addresses or on a header-seeded state.

### 5. Link boundary

**Import fold (`ImportAir`):**
- On the first item row, acc = H(87,total); on a first-row end, acc = `import_fold([])`.
- `total` is constant over items, i starts at 0 and increments, and on the end row i = total.
- next_acc = compress(acc, core), and each item sends its leaf, compress(H82, core), to the path table toward the before root.
- The end row hands acc to the statement. Zero imports are handled.

**Export tree in L:**
- Branches compute compress(compress(H85, kl), kr), with the canonical split checked by the power and slack bytes.
- Each leaf opens H(81) → address → info → axioms → k, and then the leaf.
- The K side (`exports_air` and `export_node`) uses the same canonical shape over positions. Equal roots with full core openings bind L's export sequence to K's, under assumption 7.4(b).

**Must-reject tests** exist and test what their names say:
- `header_last_core_does_not_open_at_a_leaf`
- `core_leaf_binds_info_and_axioms_in_order` (swapping info and axioms fails the hash lookup)
- `header_last_export_branch_fails_the_compression_lookup`
- `first_import_accumulator_binds_tag_and_count` (including the v2 ZERO seed)
- `import_total_agrees_with_every_item_and_the_end_index` (its second half is caught by the end-row i = total equation)
- K's "extra live import in the count" and "nonzero count on an empty import fold"

The only gap is F4. I did not run any of these tests.

### 6. Keys and budgets

- **Pins:** all 8 limb arrays in `DESIGN.md:5050-5053` equal `docs/reports/s1-keys.json` (checked programmatically). The J pair also appears in the historical `b4-checks.json`, which agrees with "J reproduces the B5 pair".
- **L columns:** 47 AIRs with totals (1991, 637, 2666), so 2000 − 1991 = **9 spare**. The derivation from B5's (1958, 635, 2656) holds: L42 goes from (44,4,56) to (45,4,66), and L44 from (26,3,1) to (58,5,1), which is +32 columns (info, axioms, first, second) and +2 hash slots.
- **K totals:** (26,230; 12,054; 10,404). This equals B5's (26,285; 12,045; 10,428) plus the per-table changes listed. The largest AIR is 868 wide, with 948 interactions and 696 constraints, as stated.
- **Security bits:** recorded as K 100.0898, L 100.0117, J0 and J 100.1080. WHIR is the binding term for all four, and each is at or above the 100-bit floor. The stacked-reduction terms (K 107.9486, up from 107.9456; L 111.668) move in the stated directions. These are calculator outputs that I could not re-derive without running the tool.
- **Init probe:** the padded-cell increase of +96 (64 + 32) for unit 25900 is consistent with the column changes.

### 7. Records

**Accurate:**
- DESIGN section 10.18 says what was measured, on which commits, and under what conditions: concurrent load, matched v2/v3 certificates for units 1383 and 25900, 415 tests passed with 1 ignored and run separately, 81/139 vector fields, 25 theorem checks (15 unconditional and 10 conditional, which I verified in `s1-demonstrations.json`) across 22 packages, and 5 must-reject cases.
- It is also explicit about what was *not* done: no false theorem was produced, and timings are observations.
- The commit list in `s1-checks.json` covers all 52 S1 commits.
- The final circuit review range (`2390271..7fd0bed`) is correct, in that no AIR source changed after `7fd0bed`. The only later non-test change is the tracer fix `787ac90`, which DESIGN mentions.

**Old-form findings (question 20), both accurate:**
- **Axiom sets:** for two pseudorandom digests, ordering holds with probability (1 − 1/p^8)/2. A reopening replaces real members with pseudorandom addresses that a native allowlist rejects, so "does not show acceptance under an honest allowlist" is correct.
- **Nat literals:** the attack needs two blocks (n ≥ 15). For 15 ≤ n ≤ 21 there is extra mandatory padding. At n ≥ 22 the cost is (2^24/p)^16 ≈ 2^−110.5. The "conditional consequence" wording is right.

**Open points:** the implications for v2-pinned proofs are left implicit (F5), and the reviews are labelled "independent" (F6).

---

## What I did not review

- Commit `10b23e0`, which comes after `345b4ed`.
- The tracer emission internals (`emission/nested/expansion.rs`, `restoration.rs`) beyond the one-line fix.
- `witness.rs` and `hash_witness/direct.rs` in detail, and the selector-group layout code.
- The changes to the planner and pipeline (`vlean-plan`), the join tests, `vlean-spike/examples/real_fit.rs` and `scripts/b4-recheck.py`.
- The per-AIR K inventory beyond totals and maxima, and the derivation of the security calculator's terms.
- The demonstration data beyond counts, and the Init estimate reports.
- Most bodies of the K test files.

Per the brief, I ran no cargo commands, tests or provers. My only computations were short Python scripts, kept outside the checkout.
