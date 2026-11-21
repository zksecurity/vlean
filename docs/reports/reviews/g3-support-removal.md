# G3 review: removal of result support containment (ece0041 against bdcfa24)

**Verdict.** The removal is sound and keeps K and replay in agreement. No catalog rule is a counterexample to the inclusion corollary. Removing the check does not change acceptance for any split of a recorded derivation. The commit is not complete, though. It leaves three tests that fail by inspection: the replay fixture is shared, so four test runs are affected. It also leaves the key record in DESIGN out of date. These are test and text findings, not soundness findings.

This was a read-only review at `ece0041` in `/root/.t3/worktrees/vlean/d8af201a-480d4bec3337949d`. I ran no builds, tests or proofs. Every "fails" below comes from reading the code.

---

## Findings

### R1 (high, tests). Three tests that the commit did not touch now fail

`git diff ece0041^ ece0041 -- crates/vlean-circuit/src/tests crates/vlean-refcheck/tests` is empty.

1. **`structural_support_of_conditional_result`** (`crates/vlean-refcheck/tests/replay/judgment_boundary.rs:616`).
   - It still calls `reject(&c, "judgment result introduces a free variable")`.
   - That message no longer exists in any crate. Native `judgment_core` now accepts the piece, so `check(..).unwrap_err()` panics.
   - The circuit crate includes this file through `#[path]` (`crates/vlean-circuit/src/tests/judgment_boundary.rs:6`), so the test fails in both `vlean-refcheck` and `vlean-circuit`.
   - In the circuit wrapper, native succeeds, so the wrapper runs the debugger on an accepted K trace. The panic then comes from the fixture's own `reject`.
   - Fix: turn it into an accepted conditional piece and assert that both checkers accept it. Note in the test that its import, `Check(Prop, fvar(0, Prop))`, is underivable. The G2 verification asked for exactly this.

2. **`judgment_boundary_rebuilt_openings`** (`crates/vlean-circuit/src/tests/judgment_boundary.rs:253`, `:258`, `:263`).
   - The mutations "expression offset", "open digest" and "closed digest" still read the digest as `records[&(Bus::OpenExprHash, _)][2..]`.
   - The record is now `[bound, digest[8]]` (`witness.rs:300`), so the slice has 7 elements.
   - Because of that, `try_into::<[F; 8]>().unwrap()` panics, and so does `copy_from_slice(&[F::ONE; 8])`. The panic happens inside the `build_with` closure, which `reject_trace` does not catch.
   - Fix: use `[1..]`.

3. **`judgment_boundary_single_deletions`** (`crates/vlean-circuit/src/tests/judgment_boundary.rs:306`).
   - `judgment-field-probes.txt` was not regenerated.
   - The FVAR line `open-expression-1 5 12 …` still records 12 interactions; the AIR now has 10. The compound, PROJ and opening AIRs also changed width and interaction count.
   - So the `assert_eq!(packets(dag), (nmsg, messages))` check fails at the first changed AIR.
   - From the key record I expect the new totals over the probed AIRs to be 734 equations (unchanged) and 992 interaction slots, down 9.
   - DESIGN §10.21 now calls the fingerprint "old", but the test and its frozen file are still in place. Either regenerate the file or retire the test.

`judgment_boundary_support_cost` (`:606`) still passes, but it still bins `axiom-*` tables as "set", and its name describes the removed check. Rename it to an open-hash cost sample, as the G2 verification proposed.

The DESIGN §10.21 regression paragraph ("focused boundary command passed 37 tests") describes G2, and nothing records a run after the removal. Given the three items above, the commit cannot have passed `cargo test -p vlean-circuit judgment_boundary` or `cargo test -p vlean-refcheck`.

### R2 (medium, text). DESIGN still states the G2 kernel key as current

`docs/reports/g3-keys.json` differs from `g2-keys.json` only in the K and L pins, the K inventory, K's cached rows and K's `stacked_reduction` term:

| Item | G2 | G3 |
|---|---|---|
| K columns / interactions / constraints | 27,676 / 12,419 / 10,556 | 27,643 / 12,410 / 10,556 |
| K cached expression rows | 154,048 | 153,918 |
| K `stacked_reduction` | 107.871 | 107.873 |
| K total bits | 100.089831 | 100.089831 (unchanged) |

- The maxima (868 / 948 / 696) and the AIR count (224) are unchanged.
- The L, J0 and J inventories and their bits are unchanged.
- The J0 and J pins are unchanged; the K and L pins changed.

DESIGN §10.21 (`DESIGN.md:6309`) still gives the G2 K row. Its pin table has no K or L row for G3, and it links only the G2 key record. The only reference to `g3-keys.json` is the test at `crates/vlean-join/src/tests.rs:720`. DESIGN is the source of truth, so it needs:
- a G3 K row;
- the K and L G3 pins;
- a link to the G3 key record;
- one sentence explaining why J0 is unchanged even though L's pins changed (the next item).

### R3 (low, text). Widths given for G3 budgeting are the pre-removal widths

DESIGN §10.21 still gives:
- open relation widths of FVAR 36, APP/LAM/PI 55, LET 75 and PROJ 75;
- "93 cells per import row and 98 per export row".

The key record now gives FVAR 33, APP/LAM/PI 52, LET 71 and PROJ 74, and 91 per import row and 96 per export row for kinds 1–4. CONST, BVAR, SORT, NAT, STR and LvlLeq are unchanged. All of these deltas match the removed columns exactly; the arithmetic is under Coverage, item 5.

The new heading "G2 cost before decision 98" covers the budgeting paragraph. It is unclear whether the width table that follows also counts as historical. ROADMAP G3 still says "DESIGN §10.21 gives opening widths and samples", so G3 would budget from stale widths. Add the current widths, or point the budget to the key record.

### R4 (low, process). Row 98 does not ask the owner to confirm

- The G2 verification (P1) and the G2 design review (F1) both treat keep-or-drop as the owner's decision.
- Row 98 reads "Coordinator … Report this decision to the owner".
- Rows 96 and 97 say "awaiting owner acknowledgment/confirmation".
- `g2-dispositions.md` F1 and the test-table row at `:65` still say that K enforces support. The G2 verification listed F1 as text to change.

Suggested change: mark row 98 "awaiting owner confirmation", and add a superseded note to dispositions F1.

### R5 (nit, wording). The rules §4 qualifier is broader than needed

- Rules §4 now says inclusion holds "in a derivation from valid declarations".
- The induction needs only two things:
  - the derivation has no judgment assumptions;
  - constant types and values, and recursor right-hand sides, are closed.
- K and replay already enforce that closedness structurally: closed `ExprHash` has no FVAR provider, and `fvb(rhs) = 0`.
- Declaration validity itself is not used, and DESIGN `:230` already states inclusion "even when a typing antecedent fails".

Suggested wording: "in any derivation without judgment assumptions". The §12 G1–G5 paragraph still says "including variable identity, support, …". Here "support" now means only slot support; consider saying "slot availability".

---

## Coverage

1. **No other reader of the removed sets or columns.**
   - Every use of `AxiomUnion` and `AxiomSingleton` outside tests is declaration accounting: `hash_air.rs:305`, `rule.rs:1447–1457`, `rule/family.rs`, `rule/nested/publish.rs`, `store.rs:227`, and the providers in `axiom.rs`.
   - There are no remaining reads of `supports`, `local_singletons`, `intern_support`, `support_sets` or a `support` column.
   - In the code, `OpenExprHash` is provided only at `judgment.rs:61` and consumed only by `judgment.rs:8`.
   - Across all crates, no non-test source mentions "support" for this purpose: not in Link, Join, plan or verify.
   - The only remaining test readers are the stale `[2..]` slices of R1.2.
   - `Cost.set_tables` has no other reader, and no serialized `Cost` in the repo uses that name.

2. **Witness consistency.**
   - The provided message `[id, bound, digest(8)]` matches `record::<9>` destructured as `[rank, digest @ ..]` and the witness record `[bound] ++ hash`.
   - `axiom_sets` now allocates only the empty set, certificate sets, family axioms and declaration singletons.
   - `unions()` and `subsets()` are driven by demanded messages, so no support union or subset row is emitted.
   - Support sets used fresh ids after the declaration singletons and were never referenced by a declaration-side request.
   - The removed `support_sets` also rejected, on the witness side only, a child that came after its parent. The `Expr` store constraint `y < id` still enforces that order in the AIR.

3. **Rank bounds and slot authentication, unchanged.**
   - Every child lookup still enforces `child.bound ≤ bound`: the carried type of an FVAR, the target of a PROJ, and every compound child.
   - CONST and PROJ still enforce `owner.rank ≤ bound` and read `Address`.
   - The root bound is 0 on import and `rank − 1` on export. All of these values are range-checked.
   - On the native side, `judgment_operand` still walks every `OpenExpr` child, including carried types and closed compound subtrees. It checks availability at every `Address`: imported, or admitted with `q < rank` and an `Admitted` fact.
   - The removed native code called `compute` on fvar nodes only to collect digests. The final root `compute` covers those nodes, so no refusal path was lost.

4. **Closed digest separation, unchanged.**
   - Only BVAR, SORT, NAT and STR read `ExprHash`, under `fvb = 0`. The per-AIR kind equality fixes this.
   - Compound nodes always use the open relation, and no closed consumer looks up `OpenExprHash`.

5. **Inventory deltas.** Every changed K AIR matches the removed columns. The table lists width and interaction changes; scalar constraints are unchanged in every AIR.

   | AIR | Width | Interactions | Removed |
   |---|---:|---:|---|
   | FVAR | −3 | −2 | support record column, support and singleton inputs; singleton and union lookups |
   | APP, LAM, PI (each) | −3 | −1 | two record columns and the support input; the union lookup |
   | LET | −4 | −1 | three record columns and the support input; the union lookup |
   | PROJ | −1 | 0 | one record column (a single child set needed no union) |
   | CONST | 0 | 0 | had no sets |
   | Imports, kinds 1–4 | −2 | 0 | two record columns |
   | Exports, kinds 1–3 | −2 | −1 | two record columns; the containment union |
   | Export, DefEq | −2 | 0 | two record columns |

   The totals match the key record: −33 columns and −9 interactions.

6. **Declaration AXSET accounting, unchanged.** Admission singletons, slot and type unions, family, nested and publish unions, and the axiom-set store and prefix rows for certificate sets all have identical code.

7. **K/replay parity on conditional imports.**
   - Before the removal, both checkers tested containment only on positive-rank Check, Infer and Red exports, and neither tested imports. Now neither tests anything.
   - Every other boundary predicate is in code the commit did not touch. The G2 verification's item-2 comparison therefore still applies.
   - On the former negative fixture, both checkers now accept by inspection. K sees an FVAR open hash with bound 0 over a SORT bridge, an import opening, and an infer-check row at rank 1 with an export at bound 0.

8. **Pins.**
   - K's pins changed with its VK, and L's pins changed because L's key records the K pin.
   - J0's pins are the same even though L's pins changed. The root verifier checks the propagated child pins as metadata (`vlean-join/src/root.rs:223–231`), so J0's key depends only on L's unchanged inventory.
   - At G2, J0 changed because L's AIR 19 changed shape. That is consistent with this.
   - I did not regenerate keys. The pins are checked only by `judgment_boundary_production_key_pins`, against `g3-keys.json`.

9. **Remaining conditions.** Every §8.14 condition in the G2 verification's item-1 table is unaffected except the support row, which is gone. The T1 constraints are still present:
   - `lt(0, rank)` at `judgment.rs:75`;
   - `owner.rank ≤ bound` at `:29`;
   - operand `lbr = 0` at `:98`.

---

## Counterexample search: inclusion corollary and split equivalence

`support(X)` is the set of fvar digests reached structurally, including carried types. I checked every rule that concludes Check, Infer or Red in rules §14.1:

| Rule | Why the result's support lies within the subject's |
|---|---|
| check-fvar, infer-fvar | the carried type is part of the fvar's own support |
| check-sort and infer-sort; check-pi and infer-pi | sorts, levels only |
| check-const and infer-const; check-nat, check-string and their infer forms; red-delta | closed after LInst |
| check-app, infer-app | `Inst(B, [a])` with `pi A B` a Red-reduct of the type of `f`; by IH it lies within `support(f) ∪ support(a)` |
| check-lam, infer-lam | `Abs(B', [x], d)` with `fvb(B) ≤ d`. Survivors have level below `d`. Their carried types have `fvb ≤ level`, so x is absent from them. The result lies within `support(b) ∪ support(A)` |
| check-let, infer-let; red-beta, red-zeta | Inst of subterms |
| infer-check | equal to its Check premise |
| check-proj, infer-proj | The cursor instantiates a closed constructor type with params and `proj(c, j, x)`. The params come from a Red of an Infer of `x` |
| All `red-nat-*` | literal or closed constant results |
| red-iota | closed rhs applied to the prefix, ctor fields of a Red of the major, and the tail |
| red-iota-k | no fields; prefix and tail |
| red-iota-eta | fields are projections of a Red of the major |
| red-iota-string, red-proj-string | closed expansion and its Red |
| red-proj | an argument of a Red of the target |
| red-quot-lift, red-quot-ind | `function` from the prefix, `x` from a Red of the major, and the tail |
| red-app, red-trans | IH |

No rule introduces support. DefEq is exempt and was never checked. Admission rules conclude no Check, Infer or Red.

**Split equivalence (decision 95).**
- Take a split of a recorded derivation.
- Every cut judgment is derivable without assumptions: it has the producer's sub-derivation.
- By the table, it satisfies inclusion. So the removed check never rejected an honest cut, and removing it accepts the same honest splits.
- The only pieces the removal newly accepts have an underivable judgment import, such as the old fixture.
- K's statement is "valid imports imply valid exports". That statement is vacuous for such a piece.
- The piece can affect a published tree only if Link discharges the import. Publication refuses every remaining judgment import.
- This relies on Link discharging imports only from exports by well-founded composition. The removal leaves that unchanged, and I did not re-audit it.

---

## Limits

- I ran no builds or tests. R1 is from inspection, but each item is a definite type or length mismatch, or a removed message.
- I did not regenerate keys or check K compilation warnings.
- Link and Join well-foundedness was not re-audited.
- The catalog search used the rule text in `docs/rules.md` and the §14.1 inventory, not the rule DSL sources.
