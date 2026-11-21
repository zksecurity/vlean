# G2 independent verification (frozen worktree at aef7c59)

**Verdict: G2 accepted with required changes.** I found no soundness defect. The K boundary AIRs enforce every §8.14 condition I could state, and K agrees with `vlean-refcheck` on acceptance. Two kinds of change are required.

- **Test change (T1, medium).** Three spec'd constraints can be deleted with every semantic test still passing. Only the DAG fingerprint test notices. I built traces showing that each deletion lets K accept a certificate that §8.14 forbids. Pin these constraints with trace tests.
- **Cost and design change (C1, high impact).** Support containment should be removed from both K and replay. It is the dominant cost of an open export and it carries no soundness weight under decision 95. Because the design review made this choice the owner's, the owner has to confirm the removal (see P1).

Checkout `/root/.t3/worktrees/vlean/88802c75-395c3049cc6c3842` at `aef7c59`. I built with a private `target-verify` directory and debug profile only. Every tracked-file mutation was reverted, and `git status` is clean apart from the untracked `target-verify/`.

---

## Findings

### Soundness

None. Section "Checked and found correct" lists what I tried to break.

### Test findings

**T1 (medium). Three constraints in `crates/vlean-circuit/src/judgment.rs` are not pinned by any semantic test.**

I deleted each line in turn. All 36 semantic `judgment_boundary` tests still passed; only `judgment_boundary_single_deletions` (the fingerprint) failed. I then wrote one probe trace per constraint. Each probe is rejected by the unmutated K. With the deletion applied, the AIR debugger accepts it.

| Line | Constraint | Why the existing tests miss it | Probe accepted once deleted |
|---|---|---|---|
| `judgment.rs:107` | `s.lt(&g, c(0), r)`: an export's provider rank must be positive | For kinds 1–4 the operand bound `rank−1` (line 9) also fails at rank 0, so the only rank-0 re-export test (`exact_provider_kind_operands_and_rank` variant 0, a Check) is rejected anyway. Kind 5, LvlLeq, has no operand bound, so this line is its only guard. | Import `LvlLeq(zero,0,zero,0)` at rank 0 and export it with `provider_rank = 0`. Native refuses: "judgment export requires a positive provider rank". Mutated K: `accepted=true`. |
| `judgment.rs:30` | `owner.rank ≤ bound` at CONST and PROJ | This is the only link from a reached slot's rank to the propagated bound. Every negative test uses the honest witness, which sets the bound to the true maximum rank. The root check (line 9) therefore rejects first, and the mutation in `rebuilt_openings` changes the bound of a SORT node, which reaches no slot. | The `slot_in_carried_type_needs_strictly_prior_admission` import: `DefEq(x,x)` where x's carried type mentions axiom slot 0, which is admitted locally at rank q > 0. I rewrote every `open-expression-*` bound and every `OpenExprHash` record bound to 0. Unmutated K rejects it; mutated K: `accepted=true`. This is precisely the import-scope violation of §8.14 "Binding and scope". |
| `judgment.rs:130` | `lbr = 0` on expression operands | For exports this is redundant: the rule's `conclusion` (`rule.rs:206–213`) already requires lbr = 0. For imports, the only fixture (`loose_export_and_out_of_scope_carried_type`) targets an export and fails anyway because no local provider exists. | Import `Check(bvar 0, Prop)`. Native: "judgment expression has loose bound variables". Mutated K: `accepted=true`. |

- **Root cause.** `reject_trace` (`tests.rs:555`) accepts any LogUp or constraint failure, so a negative test can pass for a reason other than the one it targets. The final-delta review flagged this as D5 and the recommendation was not adopted.
- **Severity.** For the rank-0 LvlLeq and loose-import cases the illegal trace only states an assumption that is underivable or trivially re-provable. The `owner.rank` case breaks a stated §8.14 scope rule. All three constraints are present in the code, so this is a test finding, not a soundness finding.
- **Smallest fix.**
  - Add the three probes in the appendix as permanent tests.
  - Make `reject_trace` assert the expected AIR name or bus for the trace mutations.

**T2 (medium, test and wording). The "734 roots / 1,001 slots" deletion probe is a fingerprint, not mutation testing.**

`judgment_boundary_single_deletions` (`tests/judgment_boundary.rs:306`) evaluates the constraint DAG on random rows and compares the sums with frozen values in `judgment-field-probes.txt`. Deleting any constraint, whether it matters or not, changes the sum. The test therefore shows that the inventory is complete. It says nothing about whether a semantic test rejects the weakened circuit.

Several texts present it as mutation evidence: DESIGN §8.14.5 ("The deletion probes cover every registered scalar constraint and interaction…"), §10.21, the dispositions table, and the brief for this verification. The dispositions do say the sums "detect missing entries", but not that they carry no semantic weight. In my sample, 3 of 8 deletions were caught only by this fingerprint.

Smallest fix: call it an inventory fingerprint in §8.14.5, §10.21 and the dispositions, and cite semantic mutation results separately.

### Cost and design finding

**C1. Structural support containment: remove it.** The full argument is in the item 3 section below.

At 32 locals, one Check export costs 830,528 padded cells. Of these, about 354,000 are support-set tables and most of the Poseidon2 growth of about 299,000 also comes from them. An unsplit check of the same fact is one check-fvar row.

### Process findings

**P1 (low). Support containment was kept without an owner decision.**
- The design review's F1 (`g2-design-review.md:24–27`) framed keep or drop as "Owner decision". It recommended "(a) if the measured overhead is small; otherwise (b)".
- The measured overhead is large.
- No Appendix A row records the choice, and `g2-dispositions.md` F1 treats the finding as closed by keeping the check.

**P2 (nit). Row 97 attribution.** Row 97 (AIR target 224) is attributed "G2 implementation choice, awaiting owner confirmation". It is correctly marked as not the owner's. If the coordinator set the target, it should say "Coordinator", as row 96 does.

### Wording findings

**W1 (low). Repeated declaration exports are no longer possible, but two texts still say they are.**
- The texts are `DESIGN.md:1440` ("Another valid trace may reorder or repeat cores") and `docs/hashing.md:443` ("…or repeat a core at multiple positions").
- Since 8636618, each selected admitted slot has exactly one declaration leaf: `DeclarationExportOccurrence` is a permutation (`store.rs:392`, `boundary.rs:280`). Only judgment cores can repeat, through separate openings.
- Native refuses a duplicate export slot as well, so K and replay agree; only the text is stale.
- Fix: say that only judgment cores can repeat.

### Completeness

No completeness loss found. Honest derivations satisfy support inclusion (item 3c). The scope, mode and occurrence predicates are identical to native (item 2).

---

## Item 3: support containment

### (a) What is checked, and where

- **K, OpenExprHash records.** Every `OpenExprHash` record carries a support-set id (`judgment.rs:64–93`).
  - FVAR: `AxiomSingleton(own open digest)` united with the support of its carried type.
  - Compound nodes: the union of their children's supports.
  - BVAR, SORT, NAT, STR and CONST: set 0, which `axiom.rs:26–29` forces to be empty.
- **K, Check/Infer/Red exports.** These additionally look up `AxiomUnion(ls, ls, rs, 0)`, which means support(right) ⊆ support(left) (`judgment.rs:136`).
- **K, relations reused.** The sets reuse AXSET's sorted prefix chains, `digest_lt`, and the subset and union walks (`axiom.rs`). The witness side is `witness.rs` `support_sets` and `intern_support`.
- **Native.** `refcheck/src/boundary.rs:207–247` runs the check only when rank > 0 and the kind is Check, Infer or Red. `digest.rs::judgment_operand` collects the fvar digests reached, including through carried types, and the test is `right_support.is_subset(&left_support)`.
- **Scope.** Neither checker applies it to imports, DefEq or LvlLeq.

### (b) Does any soundness argument depend on it?

No.
- K's statement (§8.11) is: valid imports imply valid exports.
- If the imports are valid, the local provider's derivation substituted with the imports' derivations is a finite catalog derivation. Rules §4 ("For availability of the premise contexts, Check(e,T), Infer(e,T) and Red(e,T) each preserve the inclusion … by rank induction") makes inclusion a corollary of that derivation. Rules §4 also states "The readings in the table, typed DefEq and structural support inclusion are corollaries of that derivability."
- If some import is invalid, the implication is vacuous. Composition (§7.4) only traces challenged exports back to invalid imports.
- Publication rejects every judgment assumption (§8.14 Publication), so an underivable judgment import can never be discharged.
- The documents agree:
  - §8.14.5: the check exists to give "replay parity on arbitrary conditional pieces whose assumptions may themselves lack support".
  - Rules §10: "Derivability of the imported judgment entails this invariant … To match replay … K checks".
  - Design review F1: "Not unsound".
  - G0 dispositions row 7: "Rank induction gives it at export … There is no separate membership table".
- The negative fixture `structural_support_of_conditional_result` imports `Check(Prop, x)` with `x = fvar(0, Prop)`. This is underivable, since Prop : Type, so K's implication already says nothing about it.

### (c) Can an honest derivation fail it?

No, as long as the catalog lemma holds.
- I spot-checked the conclusions:
  - check-fvar: the type is in the fvar's own set.
  - check-const, nat, string and red-delta: closed types or values.
  - check-app, infer-app, red-beta, red-zeta and let: the result is Inst of subterms.
  - check-lam and infer-lam: `fvb(B) ≤ d` removes every copy at d, and survivors have carried types below d.
  - projections: the type comes from Infer of the target.
  - iota, K-iota, eta, quotient and red-trans: as listed in rules §4.1.
- The G1 review reached the same conclusion: "Check rules conclude with a type they synthesise".
- So the check costs no completeness. It does make split and unsplit checking differ in cost: an unsplit batch never builds support sets.
- If the lemma were false for some rule, the boundary check would be the wrong place to find out. The per-rule semantic argument relies on the invariant at every premise, local or imported, and the boundary check covers neither.

### (d) Remove, cheapen, or keep

**Recommendation: remove it from both K and replay.** Optionally keep it as a non-normative cutter diagnostic.

Removing it weakens nothing:
- the statement and composition are unchanged;
- parity is preserved because both checkers drop it;
- one trusted assumption disappears: §12 item 10's binding of completed AXSET openings over EXPR_FVAR digests (`DESIGN.md:8335`).

What removal saves, measured on the 32-local spine with a temporary per-AIR print in `judgment_boundary_support_cost` (the honest trace grows from 149,752 to 830,528 padded cells between 1 and 32 locals):

| Table | 1 local | 32 locals | Source of the growth |
|---|---:|---:|---|
| poseidon2 | 9,632 | 308,224 | Mostly AXSET prefix-chain compressions; the 67 open-hash rows need only about 140 compressions |
| axiom-set-prefix | 1,616 | 206,848 | Support sets only |
| axiom-union | 4,400 | 70,400 | Support sets only |
| axiom-subset | 272 | 69,632 | Support sets only |
| axiom-set-store | 344 | 5,504 | Support sets only |
| axiom-singleton | 58 | 1,856 | Support sets only |

The open-hash tables themselves grow by only about 4,000 cells. §10.21 reports 354,240 cells for the set tables, but that figure leaves out the Poseidon2 share. The quadratic term disappears with the check, and cut budgeting in G3 becomes linear in operand DAG size.

If the owner wants a check anyway, a linear one exists:
- Per export opening, walk left's DAG and provide `Reach(pos, fvar digest)`. Each walk row looks up its parent's walk row, so every row is grounded at the root.
- Walk right's DAG completely: each node row demands its children's rows. Every fvar row in the right walk looks up `Reach`.
- This costs O(|DAG(left)| + |DAG(right)|) rows per export and needs no set canonicalisation and no new binding assumption.
- It buys nothing for soundness.

What has to change if it is removed:

- **Code, K.**
  - Remove the `support` and `singleton` columns and their lookups from `open_hash`. The OpenExprHash message drops from 10 fields to 9.
  - Remove `judgment.rs:135–137`.
  - Remove `witness.rs` `support_sets`, `intern_support` and the `supports` and `local_singletons` maps.
- **Code, native.** Remove the support parameter from `refcheck` `boundary.rs::judgment_core` and `digest.rs::judgment_operand`.
- **Tests.**
  - `structural_support_of_conditional_result` becomes an accepted conditional piece; note that its import is underivable.
  - `judgment_boundary_support_cost` becomes an open-hash cost sample.
  - Regenerate `judgment-field-probes.txt`.
- **Keys.** Regenerate the K, L and J0 pins and `docs/reports/g2-keys.json`, and redo the real-proof and fit checks.
- **Text.**
  - DESIGN §8.14.4 (`:2362`).
  - DESIGN §8.14.5, the support paragraph (`:2449`).
  - DESIGN §10.21: the "Budgeting a cut" support sentences and the Pi-domain table. Keep the table as a record of the removed check.
  - DESIGN §12 item 10 (`:8335`) and the G1–G5 paragraph ("…support…").
  - Rules §10, last sentence (`:2819`).
  - The dispositions, F1.
  - An Appendix A row for the owner's decision.
  - §5.1's sentence on support stays as a semantic consequence.

---

## Item 1: constraints against §8.14

| Condition | Enforced by |
|---|---|
| A rank-0 judgment fact exists only if absorbed in the import fold | `opening` `provide_once(JudgmentImport, (pos,core), g)` at `judgment.rs:154` and the fact `provide` gated by the same g; fold row lookup `(remaining, core)` with count `g·judgment` at `boundary.rs:41`. `remaining` is range-checked and strictly decreasing on valid rows, so live positions are distinct and the pairing is a bijection. Padding rows have g = 0, which forces mult = 0. M5 (turning `provide_once` into `provide`) is caught by `rebuilt_openings` "unlisted assumption". |
| Repeated judgment cores | Separate positions, each paired once. Two openings at one position cannot balance. |
| Branch selection | `judgment` flag is boolean under g. The declaration branch runs on g − j: `DeclarationImportOccurrence`, `VerifiedImport`, `ImportCore`. |
| Declaration import and export occurrences | `slot-store` `provide_once` for rank-0 slots and for admitted slots with `exported` set (`store.rs:389–392`). Slot ids are strictly increasing, so each slot occurs once. |
| Kind and offsets | One AIR per (direction, kind). The kind is a constant in the FACT header and in the choice of bus. Kinds 1–4 use constant zero offsets. LvlLeq range-checks `kl` and `kr` and uses them in both the header and the `Leq` message. Two kinds cannot share an opening. |
| Export needs an exact local provider with rank > 0 | Lookup of `(left,right,rank)` or `(l,kl,r,kr,rank)` on the fact bus, plus `lt(0, rank)` with rank range-checked. Import openings provide only at rank 0, so an assumption cannot be re-exported. For kinds 1–4 the operand bound `rank−1` also enforces this. For LvlLeq only line 107 does (T1). |
| Operand digest bound to the store node | The `open_hash` row reads its own `Expr` record. For FVAR it absorbs `x = d` from that same row and the OpenExprHash digest of `y`, the carried type of that same row. The store forces `y < id`, `lbr(y) = 0` and `fvb(y) ≤ d`. Tags 27/57/73/90 match `vlean-hash` and `docs/hashing.md` §4.1. |
| Open and closed separation | `ExprHash` providers are `hash_air::expression_hash` (no FVAR) and the literal AIR (NAT and STR only). `BlockHash` has no FVAR either. Nothing outside `judgment.rs` consumes `OpenExprHash`. The bridge runs closed → open for BVAR, SORT, NAT and STR only. Every closed consumer uses `ExprHash` or `BlockHash` and so cannot accept an open term: declaration type and value, export binding, block hash, REC_RULE rhs, nested templates, and quotient, string and family ports. |
| Slot scope through carried types and closed subtrees | Every child, including the carried type, has `child.bound ≤ bound` (line 9). CONST and PROJ have `owner.rank ≤ bound` (line 30). The root bound is 0 on import and `rank−1` on export. All values are 28-bit range-checked, so no wrap-around (p > 2^30). Rank 0 means imported with an absorbed declaration opening; rank > 0 means `Admitted` at that rank. `Address` is provided only by import openings and completed admissions. |
| Block exclusion, both directions | The single `exports` row provides `BatchMode(mode)`. Openings look up 1 (line 152; M8 caught). Admitted IND, CTOR and REC slots look up 0 (`store.rs:394–398`; M4 caught). Both seal rules look up 0 (`rule.rs:34`). Staged helpers rely on checklist item 13; F3 of the design review was declined. |
| Rule AIRs | Only the two seal BatchMode lookups changed. `premise` looks up `(fact, q)` with `q < rank`, whatever the source. |
| Degree and range | New products are `and` columns, so constraints stay at degree ≤ 3. `bound`, `rank`, `kl`, `kr`, `index` and `remaining` are range-checked. `position` is free but is matched against a range-checked index or a `remaining` value. |

## Item 2: agreement with `vlean-refcheck`

I compared the two condition by condition and found no difference in what is accepted.

- Same mode predicate: an admitted IND, CTOR or REC slot, or `adm-family-block` / `adm-nested-block`.
- Same occurrence rules: one import per imported slot, no duplicate export slot, exports of admitted slots only.
- Same slot availability: imported, or admitted with rank q below the provider rank and an `Admitted` fact.
- Same `lbr = 0` at the root, zero offsets for kinds 1–4, 28-bit offsets and provider rank (`width.rs:150–160`), exact positive-rank provider, and support rule. Item 3 covers the support rule.

## Item 4: pins and recursion

- **No Link or Join source change.** `git diff 6ffce7c..aef7c59 -- crates/vlean-link crates/vlean-join` touches only tests.
- **Generated verifier.** L's AIR 19 is the stock verifier generated for K. It went from (56,78,99) to (57,78,100). That is the only inventory difference in L, and J0 and J inventories are unchanged.
- **Pins.** J0's pins change because its child, L, changed. J is unchanged.
- **Link makes no declaration assumption.** It opens `CORE(address, info, axioms)` generically. Link and Join use only the CORE, LEAF, NODE, EMPTY, IMPORTS and EXPORT tags.
- **Key record matches §10.21.** `g2-keys.json` (SHA-256 207ec1ca…0280) was produced by the same `vlean-join/examples/keys.rs` VK-specific calculator as S1. Its totals match §10.21: K 224 AIRs, 27,676 / 12,419 / 10,556, maxima 868 / 948 / 696, 154,048 cached rows, 100.089831 bits. L, J0 and J also match. Relative to S1, only the stacked-reduction term moved, and WHIR is still the binding term.
- **Declaration-only controls.** The cell deltas (+404 and +840) agree with the widths: imports +2, exports +2, export-leaf +2, slot store +11.

## Item 5: what I ran

- **Native packages.** `CARGO_TARGET_DIR=$PWD/target-verify cargo test -j 6 -p vlean-hash -p vlean-cert -p vlean-refcheck`
  - Result: **98 passed**, 0 failed (codec 10, schema 10, vectors 6, refcheck lib 2, adversarial 3, nested 17, primitive_addresses 3, replay 46, simplify 1).
  - This matches the claim of 98.
- **Circuit boundary filter.** `cargo test -j 6 -p vlean-circuit judgment_boundary`
  - Tail: `test result: ok. 37 passed; 0 failed; 1 ignored; 0 measured; 133 filtered out; finished in 36.36s`
  - Wall time 3m01 including the build. This matches the claim of 37.

## Item 6: mutation sample

Each mutation was applied alone, the filter was rerun, and the file was reverted.

| # | Mutation | Semantic test failing | Right reason? |
|---|---|---|---|
| M1 | delete `lt(0, rank)` (`judgment.rs:107`) | none (fingerprint only) | Gap, T1 |
| M2 | delete `owner.rank ≤ bound` (`:30`) | none (fingerprint only) | Gap, T1 |
| M3 | delete child and root bound `le` (`:9`) | `slot_in_carried_type_needs_strictly_prior_admission` | Yes: debugger accepted the forbidden import |
| M4 | delete slot-store `BatchMode(0)` lookups | `both_boundary_directions_exclude_block_admissions`, `empty_family_and_nested_seals_exclude_judgment_occurrences` | Yes |
| M5 | `provide_once` → `provide` for JudgmentImport | `rebuilt_openings` "unlisted assumption" | Yes |
| M6 | delete export support union (`:136`) | `structural_support_of_conditional_result` | Yes |
| M7 | delete operand `lbr = 0` (`:130`) | none (fingerprint only) | Gap, T1 |
| M8 | delete opening `BatchMode(1)` (`:152`) | `rebuilt_openings` "mode" | Yes |

Probe confirmation:
- Without mutations, all three probes in the appendix pass, meaning K rejects each trace.
- With M1, M2 and M7 applied together, all three fail with `accepted=true`.
- Logs are in my scratchpad under `mut/`.

## Item 7: process

- DESIGN §7.3 is byte-identical to `3c49b83`.
- Rows 73, 76 and 78–81 are unchanged and still say "not reviewed". Row 85 keeps them unresolved.
- Row 92 now contains only the owner's words; G2 dropped the "Supersedes the implementation hold in row 56" sentence. Rows 94 and 95 contain only the owner's words.
- Row 96 is marked "Coordinator, awaiting owner acknowledgment". Row 97 is marked "G2 implementation choice, awaiting owner confirmation" (P2).
- The §10.21 tables agree with `g2-keys.json`, `s1-keys.json`, the dispositions and the re-run support-cost output (5/25/1/4 … 67/1978/1/4 live rows; 226 … 4,108 and 6,690 … 354,240 padded cells).

## Checked and found correct

- The import fold is a bijection between live judgment rows and openings, and every rank-0 judgment fact is absorbed.
- An export requires an exact positive-rank local provider, and an assumption cannot be re-exported (all kinds).
- Kind and offsets are fixed by the AIR identity and range checks.
- The FVAR digest absorbs the level and the carried type's open digest of its own row.
- Open and closed relations are separated. No closed consumer can accept an open term, and the bridge is one-way at the leaves only.
- Slot scope is enforced through carried types and closed subtrees: rank 0 on import, strictly below the provider rank on export, with no wrap-around.
- The block exclusion is single-valued and enforced from both sides.
- Rule premise lookups are source-agnostic.
- The declaration occurrence permutations are correct.
- The pins and inventories match §10.21, and Link and Join sources are unchanged.
- Native counts are 98 and boundary tests are 37.

## Not checked

- No release builds, real K, L or J proofs, key generation, corpus regression, or 513-test release workspace run. These were out of scope; I relied on the records.
- The staged block helpers' completion argument (checklist item 13), which the mode exclusion relies on.
- Exhaustive mutation; 8 constraints were sampled.
- The precise split of Poseidon2 rows between open hashes and support sets. "Mostly support" is estimated from live-row counts.

## Appendix: probe tests

I appended these to `crates/vlean-circuit/src/tests/judgment_boundary.rs` temporarily; they are not committed. Each asserts rejection.

```rust
fn zz_debug_accepts(traces: &Traces) -> bool {
    let circuit = KernelCircuit::new();
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        engine().debug(&circuit.airs(), &proving_ctx(traces));
    })).is_ok()
}

// LvlLeq rank-0 re-export (pins judgment.rs:107)
let (mut c, _) = emit(PHASE, &["baseP"]);
let zero = c.stores.levels.rows.iter().find(|r| r.node.node == LevelNode::Zero).unwrap().seq;
let opening = fact(JudgmentKind::LvlLeq, zero, zero);
let z = hash::level_zero();
let ai = hash::judgment(5, 0, 0, &z, &z).unwrap();
let core = hash::to_u32s(&hash::core(&ai.address, &ai.info, &hash::axiom_set(&[]).unwrap()));
mixed(&mut c).imports.push(ImportEntry::Judgment { opening, core });
mixed(&mut c).exports.push(ExportEntry::Judgment { opening, provider_rank: 0 });
let (traces, _) = crate::witness::build(&circuit, &c, &vk).unwrap();
assert!(!zz_debug_accepts(&traces));

// Import reaching a locally admitted slot with all open bounds rewritten to 0 (pins :30):
// take with_import from slot_in_carried_type_needs_strictly_prior_admission, then
crate::witness::build_with(&circuit, &cert, &vk, |rows, records, _| {
    for (name, rs) in rows.iter_mut() { if name.starts_with("open-expression-") {
        for r in rs.iter_mut() { r.insert("bound".into(), F::ZERO); } } }
    for ((bus, _), v) in records.iter_mut() { if *bus == Bus::OpenExprHash { v[0] = F::ZERO; } }
});  // assert rejection

// Import Check(bvar 0, Prop) (pins :130):
let loose = add_expr(&mut c, ExprNode::Bvar { index: 0 }, 1, 0, 0, 0);
// core = judgment(1,0,0, expr_bvar(0), expr_sort(level_zero())); import it; build; assert rejection
```
