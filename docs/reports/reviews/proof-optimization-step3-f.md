## Item F review: commits dfeb4d4 and 67e0dce

**Verdict: the requirement is met.** I found no blocking issues. I did not build or run anything.

### Does the sweep match accepted-new.tsv?
I encoded `active_exception` and `inactive_exception` from `crates/vlean-circuit/src/tests/mutation_sweep.rs` and compared them, column by column, with every row of `accepted-new.tsv` (767 rows, 9 labels).

- **Outside both lists:** none, for every label. That covers APP, CONST, FVAR, LAM-open/closed, PI-open/closed, PAD and inst-app pad3.
- **Inactive lists are exact:** every column they list appears in the TSV, so none are left over. Inactive and active lists never overlap.
- **Active exceptions are the four reviewed classes:**
  1. The selected-kind inverse is arbitrary because its difference is zero: FVAR 24, CONST 61, APP 112, LAM 115, PI 118.
  2. APP binder zero-test columns 140/141.
  3. Closed-binder inverse 141 on LAM-closed and PI-closed.
  4. `choose` at a tie, columns 143/147/151. This one also checks the row and the value: `row[128+l] == rhs` and the new value is 0 or 1. The TSV accepts these cells only as "0 (v=1)", which agrees.

  Some active-list entries never fire on a given fixture row, such as APP 143 or LAM-closed 147/151. That is expected: the tie guard is false on those rows.
- **No exceptions on the other AIRs:** the inst-app, red-app and red-beta active rows and the Range16/Range12 rows get no exceptions at all. This matches the archived review, which found every mutation there rejected.
- **The fixture is pinned:** the test asserts width 156, column 0, the kind, and whether the binder is closed (`row[136]==0`), so the column numbers in the lists cannot silently drift.

### Zero gates versus product cofactors
The comment tells the two cases apart correctly, and the code agrees (`air.rs:628`):
- In `maximum`, the boolean check and the range check on `choose` are gated. The product `and(choose, a-b)` is not.
- So on inactive rows, the lookup/gadget cells (26..59, 63..110, the inverses) are free because their **gate is zero**.
- `choose` at 143/147/151 on CONST, FVAR and PAD is free only because the **cofactor `a-b` is zero** (a tie) on that particular row. FVAR is missing 151 because limb 2 is not a tie there.
- APP 140/141 matches the review's reading in `proof-optimization-step2-tests.md:95`: the binder gate is zero, and `decrement = binder·(1−zero)` is an ungated product with a zero cofactor.

### Minor (non-blocking)
- **`choose` on inactive rows is allowed by column only.** On CONST, FVAR and PAD at 143/147/151, the tie condition is not checked, unlike the active case. This is harmless on today's pinned fixture, but adding the same tie guard there would make the cofactor-versus-gate split something the test enforces rather than a comment.
- **Inactive exceptions accept any value.** The TSV sometimes accepts only some of {+1, 0, big}. Allowing any value at column level is a reasonable allowlist.
- **The sweep checks one direction only.** It never asserts that a listed freedom still exists. That is acceptable under the stated requirement.
- **A one-row trace would break the window logic,** because prev = r = next. It cannot happen with these fixtures.

### Design docs
- **The DESIGN.md addition is accurate.** The `maximum` result is unconstrained when its gate is zero, because the boolean and range checks are both gated. I counted 10 gated `maximum` callers: store.rs ×3, natural.rs ×5, family.rs ×1, air.rs:613 ×1. product.rs keeps the two-branch `product_step_maximum` twice, and the "four columns, three interactions" saving is a deferred note.
- **It sits in an odd place.** It is under "Phase D circuit measurements" and is really a circuit-gadget obligation. It would fit better next to the gadget description.
- **The wording carries some history.** "The constraint review derives…" is slightly at odds with the lean-DESIGN rule.
- **The sweep itself is not mentioned in DESIGN.md.** That is fine: the test header cites the e4aa96f review (the commit exists), and the archived reviews in dfeb4d4 contain the disposition table. The review's line 157 asked for a "permanent allowlist", and this commit delivers it.
