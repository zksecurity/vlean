# Independent review record: B3: planner, pipeline and native verifier

Reviewer: Claude Opus 5.5, started by the coordinator as a separate read-only agent with no access to the worker's conclusions. Commit reviewed: `65ee233`. Date: 2026-11-19 to 2026-11-20. The text below is the reviewer's report, unedited. File and line references are to the reviewed commit.

---

I found no soundness break in the trusted verifier or the root check. The real gaps are in the evidence: one negative test checks a helper that the root check never calls, the Init dry run says nothing about realistic budgets, and some reported numbers have no committed record.

## Soundness of the trusted verifier or root check

**Trace of one accept** (`vlean-verify/src/main.rs:15-28` → `lib.rs:240-299`):
- **From the consumer:**
  - the export, parsed by `Export::read` (`export.rs:129`);
  - the policy: `root`, `theorem`, `allowed_axioms`, `before`;
  - optionally the prior proof bytes.
- **From the prover:** the opening (`address`, `axiom_set`, `axioms`, `path`) and the final proof bytes.
- **Generated locally:** K, L, J0 and J come from `vlean_join::generate_keys()` (`lib.rs:237`, `join/src/lib.rs:158-186`), and the pins from `generated_pins` (`join/src/lib.rs:261-278`).
- **Recomputed:**
  - the before root: E, the postorder fold of the policy tree (`root.rs:87-111`), or the prior proof's statement checked as E → P₀ (`root.rs:112-121`);
  - the theorem's address and info, from the export (`lib.rs:117`, `export.rs:273-279`);
  - the allowed axiom addresses (`export.rs:263-272`);
  - the axiom set from the exhibited list, the leaf from the recomputed address and info, and the path fold to `verified.after()` (`lib.rs:136-145`).
- `opening.address` and `opening.axiom_set` are only compared against recomputed values; they never feed the leaf.

**Attempts:**
- **(a) Other keys, a link proof, another profile:** no way found.
  - The PV layout, flag and depth (`root.rs:166-179`), the VK pre-hash (`:182`), the single cached commit at AIR 3 (`:183-196`) and all four pin pairs (`:197-215`) are checked against local keys before the STARK check.
  - A link proof fails the layout check ("final proof does not use the join frame"). A proof under a different transcript key fails "root STARK" (`workflow.rs:272-273`).
- **(b) A before root that is not justified:** no way found. `Before::Closed` reads P₀ from the final proof and requires the prior proof to state exactly E → P₀ under the same pins (`root.rs:113-119`). Mixing a prior proof with an assumption list is rejected (`lib.rs:258`).
- **(c) Address not recomputed, or steered by the manifest:** no way found. `vlean-verify` never reads the manifest, and the address comes only from the consumer's export.
- **(d) Axiom list:** no way found.
  - `axset` requires strictly increasing words (`lib.rs:106`). That order is the same as `cmp_digest` (`hash/src/lib.rs:721`), and canonical limbs are enforced.
  - Each exhibited axiom must map to an allowlisted name that resolves to a safe `axiom` in the export.
  - The leaf binds the exact set, so a superset or subset fails the fold.
- **(e) Path and leaf:** no way found. The leaf is built from recomputed values and the fold target is the authenticated after root.
- **(f) Parser leniency:** no way found.
  - Duplicate keys at any depth are rejected (`json.rs:487-496`), and so are trailing data (`from_str`), unknown fields (`export.rs:33-71`), and duplicate name, term or declaration indices (`:185`, `:197`, `:251`).
  - Child indices must be lower than their parent's (`:441`, `:485`). Name numerals are exact under `arbitrary_precision`, which is declared in `vlean-verify/Cargo.toml:12`. Indices go through `as_u64`.
  - The ignored fields (binder info and names, `nondep`, `mdata`, hints, theorem value, `all`, `numNested`) do not affect the kernel statement.
- **(g) The three routes:** each is sound.
  - A self-assumed theorem is reported: `theorem_assumption_index` is set and `conditional: true`.
  - However, without `--require-unconditional` the CLI exits 0 and prints the JSON. There is no stderr warning (`main.rs:25-28`), and `Verifier::verify` returns `Ok` for any conditional result.
  - **Fix:** require unconditional results by default and make conditional acceptance an explicit opt-in flag that prints a warning.

**Root-check API (item 2):** nothing found.
- `JoinKey` fields are private, the struct does not derive `Clone`, and `generate_keys()` is its only constructor.
- The kernel pin is recorded at key generation (`join/src/lib.rs:164-171`).
- `verify_root` no longer takes pins.
- `AuthenticatedRoots` has private fields and is built only by `verify_root`. `verify_theorem` is private, and `check_prehashed_opening` opens only `self.after`.
- `prehashed::Assumption` puts trust in the caller's triples, as documented, but does not bring back pins or unauthenticated roots.
- The `OnceLock` cache in `generated_pins` relies on deterministic key generation, which is documented.

## Evidence that is weaker than reported

1. **The different-kernel negative test exercises the wrong function** (`join/src/tests.rs:560-589`).
   - It does build a genuinely different K: a 15-bit range table, with a different cached commit asserted.
   - It also shows that the link pre-hash does *not* depend on K (`assert_eq!(other.pk.vk_pre_hash, first.child.pre_hash)`). The K pin in the public values is therefore the only native barrier.
   - But it calls `expected_keys` (`lib.rs:246-258`), which `verify_root` never uses. The root check's K binding is tested only by changing public-value limbs (`tests/tree.rs:102-117`).
   - DESIGN 10.14 ("The pin check rejects it") overstates this.
   - **Fix:** prove a J0 over an L proof of the alternative kernel and assert that `verify_root` rejects it with "root key pair at 1".
2. **The real-proof table, the 16-job resume log and the throughLet/throughDelta replan have no committed record.** `docs/reports/b3-plan-init.json` holds only the dry runs, and nothing in the repository reproduces the replan. **Fix:** commit the raw JSON or remove the claims.
3. **The second address implementation is checked only on small fixtures.** The verifier's address code is compared with the importer only on PhaseA plus three fixtures (`lib.rs:343-363`), not on all of Init. **Fix:** run the interface comparison over the full pinned Init export.
4. **The workflow test reuses artifacts.** It reuses whatever is already in `target/b3/phase-a` (`workflow.rs:100-114`, `:247`, `:64-71`). A rerun proves nothing fresh except the withheld join, although everything is still re-verified under current keys.

**Item 3: the changed join tests are now verified.**
- Independent libraries on a common base: `verify_root(&first,&recursive,&combined,Before::Assumptions(&assumptions[..5]),hash::node(&mb,&a))` (`tree.rs:474-480`).
- Non-empty one-child Replace: `verify_root(…,&moved,Before::Assumptions(&moved_before),hash::node(&duplicate,&outer_sibling))` (`:543-549`).
- Two-child Replace with direction bits 1 then 0: `verify_root(…,&two,Before::Assumptions(&moved_before),edited)` (`:550-556`). Only one child order is tested.
- The mutually dependent batches:
  - Both conditional links pass the backend check (`:423-427`).
  - Both cycle joins pass `backend_check(&first,&cycle)` (`:431`).
  - Both cycle joins are natively rejected from E (`:435-438`).
  - Neither is natively accepted against its own before tree.

## Completeness or robustness

- **Planner (item 4):** no soundness-relevant check lives only in the planner or pipeline.
  - **Order:** every import is either in a topologically earlier group or in base or assumption cores (`select.rs:455-466`, `:476`). `assemble` fails if an import has no path to the current root (`lib.rs:157-163`).
  - **Library shape:** follows 7.5 (`lib.rs:166-200`): fill at E, append at the base root, then right-child anchors. The oracle test checks this for 1 to 9 batches, with and without a base and assumptions.
  - **Assume mode** puts exactly the entries of failed units not already in the base into the tree (`select.rs:379-395`). That includes unused ones, so a consumer of the conditional route must accept about 56,000 to 59,000 premises.
  - **Manifest:** a consumer can recompute the root and any path from the manifest alone (`tree.rs:228-288`).
- **Memory estimate:** the planner's estimate (`select.rs:21-25`) is about 2.8× too pessimistic against section 10.6:
  - 700,826 rows → 21,782 MiB estimated, 7.65 GiB measured;
  - 83,645 rows → 4,171 MiB estimated, 2.31 GiB measured.
  - With the hard 10,240 MiB cap (`select.rs:348`), no batch above about 296,000 rows can ever be planned, although 437,979- and 700,826-row units were proved within 8.2 GiB. **Fix:** recalibrate it against the 10.6 data.

## Item 5: the Init dry run

- **Budgets used:** 32 and 128 rows, with 2,048 and 4,096 MiB. The row caps are the binding limit; the memory caps alone would allow about 9,250 and 81,000 rows.
- **Realistic scale:** 10.6, decision 57 and 8.12 discuss 80,000 to 700,000 rows per declaration and batches of 13 to 16 GiB.
- **What it shows:** the "over budget" counts (53,493 and 50,319) only show that almost every declaration has more than 128 rows. The run exercises the mechanics but says nothing about how much of Init can be planned at realistic budgets, and 10.14 does not say so.
- **Likely reason for these budgets:**
  - `plan` emits and replays every candidate batch's certificate, sequentially and in one process (`select.rs:429-438`).
  - The full Init emission took 1,133 s with 16 workers (5,808-5,810), so roughly 5 hours on one thread.
  - The script's timeout is 1,700 s (`b3-plan-init.py:41`).
- **What a realistic dry run would need:** a no-replay estimate mode using only the saved records. It would group by the summed `rule_rows`, order by the importer's address-level dependencies (`u.deps`), use a recalibrated memory estimate, and label every number as an estimate. Alternatively, add per-unit import lists to the records, or parallelise replay.

## Item 6: the end-to-end example

- **What was proved:** PhaseA, 10 declarations in 4 batches (3, 1, 3, 3), with 4 K, 4 L, two J0 and one J proof.
- **What was verified:** `useAxiom` (batch 2, entry 2), from E, unconditionally, with axiom bound {baseP, baseProof}.
  - The closed-prior route and the four-premise assumption route were also exercised.
  - So was a self-assumption case (index 6), using a fresh J0 lift of link 3.
- **Resume:** meaningful but narrow. It covers one missing join file, checks that exactly that join is recreated, and re-verifies the root. It does not cover corrupt or partial files.

## Item 7: scope

- **Code:** `vlean-circuit`, `trace`, `refcheck`, `cert`, `import`, `hash`, `spike`, all of `vlean-link`, and `vlean-join` `air.rs` and `trace.rs` are unchanged. The `vlean-join` `lib.rs` changes touch only key construction and the pins.
- **DESIGN 7.1 to 7.7:** unchanged (7.8 was added).
- **DESIGN 10.9 and 10.10:** unchanged.
- **DESIGN 10.11:** one sentence changed (line 4060): "J0 for flag 2 (equivalently depthOut ≥ 1 among the accepted profiles)".

## Documentation

- 10.14 should say the dry-run budgets are far below realistic ones, and why they were chosen.
- 10.14 should state that the kernel-pin negative test exercises `expected_keys`, not `verify_root`.
- 5.4 now names `vlean-verify` as trusted. It should also say that key generation relies on the circuit definitions of `vlean-circuit` and `vlean-link`.
