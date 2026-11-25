## Review: DESIGN.md changes 2710d85 → 66d5e1e, the 3949 huge-page measurements, and G2–G4

### Summary of checks

I made no builds or edits. Everything below comes from reading the code.

- **Section and decision references are correct.** §8.4 holds the maximum gadget, §11.7 holds the widths and range tables, and §10.15 holds the planner budget. §13 questions 17–19 follow 16 in order. Appendix E still exists, and the remaining references to it at lines 14 and 2806 are correct. Decision 49 ("no shared interaction slots" in selector groups) agrees with how row 105 limits sharing to the standalone `expression-2` AIR.
- **User rows are verbatim.** Every `| User |` row matches 2710d85 exactly. The only change to the decision table is the two new rows, 104 and 105.
- **Key numbers match `docs/reports/proof-optimization/kernel-keys.json`.**
  - K: 225 AIRs; 22,495 columns / 9,206 slots / 10,268 constraints; maxima 646 / 643 / 644; 126,993 cached rows; 100.089831 bits.
  - L: 2,668 constraints and 25,168 rows.
  - J0 and J: 100.107973 bits, which also matches §10.9.
  - `expression-2` has 156 columns and 39 slots, matching the README inventory.
  - 3949: 88,126,700 cells, against a cutoff of 79,953,920.
- **Encodings match the code.**
  - `maximum` (`air.rs:628`) is b + q(a−b), with one gated range check on 2t−(a−b). `product_step_maximum` keeps the gated order check on each branch.
  - The arity→kind mapping matches `store.rs:141-146`, and the identifier is `seq*4+arity`.
  - Range12 (`kernel/airs.rs:137-143`) constrains the first value to 0, adds one per transition, and constrains the last value to 2^bits−1.
  - The AIR order is range16, range12, the Spec tables, then Poseidon2, which matches the "two range tables and Poseidon2" wording in §8.13.
  - `.cargo/config.toml` builds with `target-cpu=native`.
  - Workers default to `GLIBC_TUNABLES` only when the caller has not set it (`pipeline.rs:682`). Workers run in pairs only when `VLEAN_WORKER_SLICE` is set.
- **The 3949 data reproduces exactly.** All six `unit.time` and `unit.json` files in `target/integration/3949` match the README table:
  - wall time, trace time and peak RSS for every run;
  - the means 25.53 vs 20.54 s (+24.3%) and 3.712 vs 4.162 s;
  - 21.82 vs 16.38 s after subtracting trace time;
  - an RSS spread of 0.3%.
  - The timestamps confirm the runs alternated, hint first in each pair. `prove.sh` uses `${GLIBC_TUNABLES-…}`, so setting it to `''` really does turn the hint off. `census_prove` checks both public commitments against the reference checker's output.
- **The G2–G4 code is correct.**
  - **G2 (a85ac5b):** a failure in the shared `certificates` job no longer prints an error naming batch 0 and its units. When both paired jobs fail, both errors are reported, and the scope waits for both jobs before returning.
  - **G3 (59db911):** the new assertions match the existing claim, in the comment above `dependencies`, that the key lists every operand before the node that uses it.
  - **G4 (66d5e1e):** for each sampled cell and value, the test checks that the change is allowed exactly when it passes the local constraints and leaves the bus balanced. A rejected local constraint on an allowed cell now fails the test. The README sentence describes this correctly.

### Findings

1. **Appendix A preamble: the preamble leaves the status of "Coordinator" rows undefined.** The new preamble defines User rows, says Coordinator "identifies who records the choice", and says Draft choices remain open. Row 104 is a Coordinator row with no recorded owner approval, so a reader cannot tell whether it may be revisited the way a draft can. The sentence the edit removed ("can be revisited without that care") used to answer this. *Fix:* add one clause, for example "A Coordinator row without recorded owner approval is a draft choice."

2. **§10.10: the huge-page sentence does not say that 3949 is outside the planner's range.** "The hint slows the large unit 3949 proof in a 10 GiB scope" reads as though planned K workers are slowed. In fact 3949's 88,126,700 cells exceed the planner's 79,953,920 cutoff (§10.15), so the planner would never send it as one K job. *Fix:* add "(above the planner's cell cutoff, §10.15)", or point to question 19.

3. **§11.7 and Appendix E: the attribute widths are not stated.** The edit removed the Appendix E row that left the widths of "identifiers, ranks, fv-levels, and universe-parameter indices" open, and pointed to §11.7 instead. §11.7 only names identifiers, ranks and naturals as 28-bit. The code range-checks `lbr`, `fvb` and `lpb` to the same width (`store.rs:137-139`), and §8.4's maximum relies on those bounds ("Every caller must establish the operand bounds"). *Fix:* name the three attributes in §11.7's width sentence.

4. **§10.17: "K uses 151 buses" has no committed source.** `kernel-keys.json` does not record a bus count, and no test pins it. The figure is backed only by an earlier review's statement. *Fix:* add the bus count to the key record or the inventory test, or remove the clause.

5. **§8.4 Expression row (nit): "tag" means two different things.** The same section uses "arity tag" (the store selector in `seq*4+tag`) and "kind tag" (BVAR, APP and so on, in the `expression_air` paragraph). *Fix:* write "Four arity values (0–3) select the store AIR", and keep "tag" for kinds only.

6. **README, "Unit 3949 near the worker memory limit": the cost metric and the heading.**
   - Wall time minus trace time also includes key generation, loading the certificate, the reference check and verification. `census_prove` already records `prove_seconds`: the mean is 20.12 s with the hint vs 14.25 s without (+41%). System CPU time is 14.6–15.5 s vs 8.6–9.3 s, which points to page-handling overhead. *Fix:* report these directly.
   - Peak RSS is about 7.6 GiB of the 10 GiB limit (≈76%), and nothing in the runs shows the limit causing the slowdown. *Fix:* retitle the section to something like "Unit 3949 in a 10 GiB scope", and update the anchor in DESIGN §10.10 to match.

7. **Measurement provenance and test coverage of G2–G4.**
   - `target/integration/workspace.log` stops partway through compilation at 11:37:03, seven seconds before the first 3949 run at 11:37:10, with no "Finished" line. Nothing records whether that workspace run was stopped, or whether a release build was still compiling during the six alternating measurements. A compile in progress would have competed for CPU; alternating the runs only partly offsets this. *Fix:* state which, or rerun the six measurements with nothing else running.
   - The README's "511 passed" was recorded before a85ac5b, 59db911 and 66d5e1e. `check.log` ran the mutation sweep before those commits existed. I cannot confirm that any recorded run covers the new `both_worker_errors_reach_the_launcher` test or the strengthened sweep as committed. *Fix:* record one run at 66d5e1e.
   - Every recorded suite uses `--release`, which compiles out the `debug_assert!`s added in 59db911. *Fix:* record one non-release run of the tests that call `vlean-spike`'s `interaction_rows`, such as `lookup_order` and the circuit tests.

### Opinion: keep the default the caller can override, and record the large-unit limitation

Keep both. The data shows a clear benefit on the workloads the planner actually sends: 19.6% on 3679 and 16.8% on PhaseA. The only regression is on one unit above the planner's own cell cutoff. One certificate does not justify a size-based switch, and the README already says so. The override (`GLIBC_TUNABLES=''`) is cheap and already documented.

The useful next measurement is one planner-admitted batch close to the 79.9M-cell cutoff. That would show whether the regression begins inside the range the planner admits, and only then would a size-dependent default be worth discussing (question 19). Until then, the one-line limitation in DESIGN is appropriate, provided it carries the cutoff reference from finding 2.
