I approve ecd4b02. I found no soundness, completeness or multiset defects. I read the code only: I did not build, run tests, generate keys or prove anything.

**AIR equations and gates** (`crates/vlean-circuit/src/store.rs:128-260`, helpers in `air.rs`)
- **Selectors:** each kind selector is `g_k = and(valid, is_zero(valid, kind − k))`. The product column is defined on every row (gate `c(1)`), and the zero test is enforced whenever `valid` is set. So `g_k` is exactly the kind indicator on a valid row and 0 on padding.
  - Tags are distinct, so `G = g_APP + g_LAM + g_PI` and `B = g_LAM + g_PI` are boolean on every row.
  - Every `lookup(…, G)` also adds `boolean(1, G)` directly.
- **Binder predecessor, all branches:**
  - `zero = is_zero(B, b.lbr)` and `t = and(B, 1 − zero)`. The product equation `t = B·(1−zero)` holds unconditionally.
  - **LAM/PI (B=1):** the zero test is enforced, so `b.lbr − t` equals the old `pred(g, b.lbr)`, including 0 for a closed body.
  - **APP (B=0):** `t = 0` whatever `zero` holds, so the right operand is `b.lbr`, as before.
  - **FVAR/CONST rows, invalid rows and padding (B=G=0):** `t = 0`. Every shared range, record and union lookup has count 0, and `maximum`/`max` are gated by G. The only remaining equations are the definitions of the Product columns (`choose_a·diff` and `t`), which any witness satisfies.
- **Maxima:** the operands are 28-bit (child `lbr/fvb/lpb` are range-checked by their provider rows, and `b.lbr − t ≥ 0`). So the `range(2·choose_a·diff − diff)` check keeps its old soundness.
- **LET:** `composite(…, None)` emits the old LET sequence in the same order (lt x, lt y, a, b, lt z, d, pred d.lbr, three maxima, three max, union with `d.ax`). Columns, constraints and interactions in arity 3 are unchanged.
- **Retained per kind:** unused-field zeroing, `recognized = valid`, the FVAR/CONST/PROJ/literal branches and the provider all keep their old form.

**Field degrees**
- Gate sums, counts and messages are affine.
- The zero test under B has degree 3: affine gate × `b.lbr` × `zero`.
- `t`, `and(choose_a, diff)` and `boolean(G)` have degree 2.
- The `max` equalities under G have degree 2.
- All of this is within the previous bound.

**Witness completeness and order**
- Every new column is a derived kind (Low, High, Record, Zero, Inverse, Product, Smaller), so `Spec::witness` fills them in column order with no input changes. `witness.rs` is untouched.
- On rows where a gate is 0, records are filled by value or set to zero, which is harmless at count 0.
- `expression-2` is a standalone spec built with `Spec::new`, so there is no record cache. It is not grouped, so the group rule requiring a bare column as provider count does not apply.

**Enabled bus multiset**
- An enabled APP/LAM/PI row emits the same messages as before:
  - Range and Range12 on `id−x−1` and `id−y−1`.
  - The two Expr child records.
  - Three maximum splits on identical values, since `diff = a.* − (b.* − t)` matches the old operand.
  - `AxiomUnion(out.ax, a.ax, b.ax, 0)`.
- Each message is emitted once with count 1. On other rows the shared slots contribute 0.

**Inventory**
- The slot and column figures check out by hand.
  - **Columns:** old APP used 32, LAM and PI 34 each, 100 in total. The new block uses 32 + 2 + 1 = 35. That saves 65, so 221 → 156 ✓.
  - **Slots:** 3×13 → 13, so 65 → 39 ✓.
  - **K totals:** 22,560 − 65 = 22,495 ✓ and 9,232 − 26 = 9,206 ✓.
- I could not check the constraint counts by hand: 79 for expression-2, and 10,299 → 10,268 for K (−31). They depend on how keygen interns the repeated `boolean(G)` and split equations.

**Mutation test** (`tests/binary_expression.rs`)
- It checks the column layout against the DAG: one union, two Expr child lookups sharing the union's count, `b = a + 8`, `zero = b + 8`, `t = zero + 2`, then 12 maximum columns.
- For each of APP, LAM and PI it does the following on a real fixture row:
  - Checks the honest `t`, the three output maxima and the union message.
  - Raises each of the three selector products by 1, expecting an `expression-2` constraint failure.
  - Applies +1 to each shared cell from `a−4` to `t+12`, plus `lbr`, `fvb` and `lpb`.
  - Applies +1 to `ax`, expecting an AxiomUnion imbalance.
  - Sets each child id to the row's own id, first breaking the split equation, then with a rebuilt wrap-around split that must fail Range12.
- The skips are exactly the cells nothing constrains: `zero` on APP, and `inv` on APP or when `b.lbr = 0`.
- Ties are safe. The honest `choose_a` on a tie is 1, so +1 makes it non-boolean. When `choose_a = 0`, `diff ≠ 0`, so +1 breaks the product. Every +1 mutation should therefore be rejected.
- `Expect` checks with `contains`, so the extra Expr imbalance in the own-id case does not mask a missing Range12 failure.

**Nits (not blocking)**
1. The test picks the binder row with the largest body `lbr`, but does not assert that `body_bound > 0` for LAM and PI. It also never runs a closed-body binder row, where `t = 0` under B = 1. So the decrement-equals-1 branch is not guaranteed to be exercised, and the saturating branch is not tested by mutation. Adding `assert!(body_bound > 0)` for binders, plus a pass over a second row with `b.lbr = 0` if the fixture has one, would pin both.
2. No test pins the inventory figures (156/39/79 and the K totals). They exist only in DESIGN, as with the previous step, so they still need confirming from a real keygen run.
