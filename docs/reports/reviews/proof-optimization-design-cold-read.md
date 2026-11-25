# DESIGN.md cold-read review: 2710d85..b26bbc6

**Scope.** I read every DESIGN.md hunk changed in this range, together with the text around each one: the stack table, §8.4, §8.12, §8.13, §10.2 constraints, §10.8–§10.10, §10.15, §10.17, §11.7, §13 questions 16–19 and Appendix A rows 104–105. I checked the numbers against `docs/reports/proof-optimization/kernel-keys.json`, `3679-air-costs.tsv`, the report README, and the current code in `vlean-circuit` (`lib.rs`, `air.rs`, `store.rs`), `vlean-spike` (`RangeAir`) and `vlean-plan` (`pipeline.rs`).

## Verified consistent

- **Key inventory.** K has 225 AIRs everywhere (§1 table, §8.12, §10.2, §10.17), and 225 is 31 below 256. The K inventory sums to 22,495 / 9,206 / 10,268, with maxima of 646 / 643 / 644. L sums to 1,992 / 637 / 2,668 and J0/J to 1,834 / 636 / 2,600. The cached rows are K 126,993, L 25,168, J0 22,378 and J 22,344. The security bits are 100.089831, 100.011720 and 100.107973. All of these match `kernel-keys.json`.
- **Interaction capacity.** `group-natural-product` has 643 slots, which gives a 2^21 height limit. The widest quotient table (255 slots) gets 2^22, and the widest String (213) and literal (144) tables get 2^23. These match §8.13.
- **Planner cutoff.** 1,700 + ⌈112·c/2^20⌉ ≤ 10,240 gives exactly c = 79,953,920. Unit 3949's 88,126,700 cells and its direct proof inside 10 GiB (8,025,232 KiB peak) match the report.
- **Range tables.** The two range tables are AIRs 0 and 1 and both are required. `RangeAir` enforces first value 0, a +1 step on each transition, and last value 2^bits − 1. `range()` performs one split and two lookups, so decision 104's "one lookup saved" is correct.
- **Maximum gadget.** The algebra of `maximum` (b + q(a−b), one range check on 2t − (a−b)) matches `air.rs:628`.
- **Expression selectors.** The `expression_air` selector argument (gated `is_zero`, then `and` with valid, then `recognized = valid`) matches `store.rs`. `expression-2` has 156 columns and 39 slots.
- **Links.** All README anchors exist (`#phase-d-kernel-circuit`, `#reviews-and-equivalence-checks`, `#rule-fusion-estimates`). The section references §10.15, §10.17, question 19, decision 105 and §11.7 all resolve.
- **Pipeline claims.** The §10.10 claims about host-native build flags, `GLIBC_TUNABLES` hugetlb, the slice-gated pairing and the per-batch retry all match `.cargo/config.toml` and `pipeline.rs`.

## Remaining defects

1. **Appendix A row 105 contradicts the log's legend.** The row says "The owner approved sharing …", but its *By* column is "Coordinator". The legend defines only two classes: "User" rows are owner decisions that must not be reopened without asking, and "the others are drafting choices and can be revisited without that care." The legend says nothing about "Coordinator". A reader therefore gets two conflicting answers about whether row 105 can be revisited freely. Row 104 uses the same undefined label.
   - The fix is either to define "Coordinator" in the legend, including how an owner-approved non-User row is treated, or to drop the approval clause.

2. **Row 104 states history.** "This revises the single-table choice" refers to a choice that has no current row and no surviving text. In present tense this would read as "A dedicated 12-bit high-limb table … saves one lookup per 28-bit check compared with scaling the high limb into the 16-bit table." Row 105's "Decision 49 *continues* to reserve…" leans the same way; "reserves" is enough.

3. **§8.4 never says the attributes are maxima.** The sentence "The first three are maxima of the children's values" was removed. The attribute table is now followed directly by "For two 28-bit operands `a` and `b`, `maximum` uses…". Nothing says that `lbr`, `fvb` and `lpb` are computed with `maximum` (the "largest" wording in the table only implies it). Nothing says how `lbr` uses it for binders either; the later "saturating predecessor" sentence assumes the reader already knows.
   - "The comparison gate" is also undefined. The code means the `gate` argument of `maximum`.

4. **§13 question 17 depends on an encoding the document no longer describes.** "Both comparisons keep two branches" and "the single-check encoding" assume the reader knows two things: that `product-step` uses a different maximum gadget (two gated `le` checks, `product_step_maximum` at `air.rs:638`), and that the §8.4 gadget is the "single-check" one. §8.4 states the gadget for 28-bit operands and says "every caller must establish the operand bounds". It does not mention that one caller (`nu + 1` up to 2^28) is exempt and uses another encoding.
   - "Keep" is also history-like wording.
   - The fix is one sentence in §8.4 naming the product-step exception and its two-branch encoding, with question 17 pointing to it.

5. **§10.8 and the §10.17 header use different names for the same quantity.** §10.8 says "L's cached K constraint table occupies 126,993 rows". §10.17 reports the same 126,993 in the K row under the column "Cached expression rows". §10.5 says K "has no cached mains", so a cold reader takes "cached expression rows" for K as a K-side expression table.
   - The column means the rows of each key's constraint DAG as its parent caches it, and the header should say so, for example "Cached constraint-DAG rows (in parent)".

6. **§11.7: "both operands" has no antecedent.** The paragraph discusses splitting one value into limbs, then says "With both operands bounded, a negative difference wraps outside the 28-bit range." No comparison or operands have been introduced in the paragraph. It needs something like "For an order comparison of two range-checked values, a negative difference …".

7. **§8.4 contradicts Appendix E on bit widths.** §8.4 still says "Bit widths are parameters (Appendix E)", and Appendix E lists identifier, rank, fv-level and parameter-index widths as "parameters". The new §8.4 gadget text, §11.7 ("Identifiers, ranks, and naturals are 28-bit"), decision 104 and the code (`INTEGER_LIMIT`, Range16 + Range12) fix them at 28 bits. Either the parameterisation statement goes, or it should say that the current key fixes 28 bits.

8. **§8.4 never says which kinds have which arity tag.** The store table says the expression store is "split by arity tag (0 through 3)". Later text relies on "disjoint expression arities" and on `expression-2`, but the document never says which kinds carry which tag. The tag is not the field count: FVAR and CONST are tag 2, SORT/NAT/STR are tag 1, BVAR is tag 0 and LET/PROJ are tag 3. A reader cannot tell that `expression-2` holds FVAR and CONST rows as well as APP/LAM/PI. The fix is a short list in the table row.

9. **§10.10 does not say how to request a worker slice.** "The scheduler runs one worker unless a finite worker slice is requested" does not name the mechanism, which is the `VLEAN_WORKER_SLICE` environment variable naming a systemd slice with a finite `MemoryMax`. The §10.10 Commands block does not mention it either.
   - The same paragraph's "planning and execution reject a budget above physical machine memory" is incomplete once a slice is set: the slice's `MemoryMax` then replaces machine memory as the bound on scope limits (`pipeline.rs`, `machine = slice …`).

10. **The report section linked from §10.15 contradicts §10.10.** §10.10 states that kernel lookup requests are canonically ordered, so dependent tables have reproducible row order. The report section linked as "Unit costs" (`README.md#phase-d-kernel-circuit`) says "Row order in the dependent lookup tables can vary between runs." That describes the Phase D runs, which come before the canonical ordering (613886c follows ecd4b02), but the report does not say so. A reader who follows the §10.15 and question 19 links meets a direct contradiction.
   - This is a defect in the linked file, not in DESIGN.md. Qualifying that report sentence would resolve it.

11. **Nearby history in §8.13.** "With one AIR per rule, K had 313 AIRs" sits next to the touched member-form line. It is past-tense history and is already carried by decision 49. It could read "would have 313 AIRs".

No dangling section references, stale counts or removed-artifact links remain in the touched DESIGN.md text beyond the items above.
