# Constraint-level equivalence review of K, `398f744..e4aa96f`

I read the frozen checkout `/root/.t3/worktrees/vlean/verify-opt-step2` at `e4aa96f` and compared it with `398f744`. I worked out my own view from the code first. Only after that did I read the DESIGN text and the `phase-d-*` reviews, to see whether they disagreed with me or missed something. They did neither (see the end of this report). I built nothing, ran nothing and edited nothing.

Unless stated otherwise, line numbers refer to `e4aa96f`. "base" means `398f744`.

## Preliminaries: shared facts about the constraint machinery

- **Constraint form, and why degree cannot exceed 3.** Every `Constraint` is `gate·(left·right − target) = 0`, where `gate`, `left`, `right` and `target` are all affine `E`. So no standalone `Spec` constraint can go above degree 3, whatever the gadgets do. Groups route a degree-4 constraint through an auxiliary `q` column (`air/group.rs:386-428`).
- **`lookup` (`air.rs:485`)** pushes `boolean(c(1), count)`. Every lookup count therefore has to be boolean on every row, padding rows included.
- **`and(l, r)` (`air.rs:471`)** defines a product column with an ungated constraint `l·r = out`.
- **`provide` (`air.rs:496`)** uses a free `Mult` column with the guard `(1 − active)·mult = 0`. All six record buses (Expr `store.rs:226`, Level `:328`, ExprArray/LevelArray `array_air`, Slot `:414`, AxiomSet `axiom.rs:46`) are provided this way, on `LookupBus`. None uses `provide_once` or a permutation bus.
- **Group lowering.** In a selector group (`group.rs`), a member's rows have `valid = 1` and every member constraint and count is multiplied by `sel_i`. Inside a rule AIR, "gate = 0" therefore only happens on standalone padding rows.

## Change 1: bounded maximum (`air.rs:612-646`)

### Constraints

**Base `max(g, a, b, out)` (base `air.rs:559-568`).** Let q = `Smaller(b, a+1)`.
1. g·q(q−1) = 0
2. L = g·q (product column)
3. R = g·(1−q) (product column)
4. `range(L, a−b)`: L·(a−b − lo₁ − 2¹⁶hi₁) = 0, plus three Range lookups [lo₁], [hi₁], [16hi₁], each with count L and a boolean(L) constraint
5. `range(R, b−a)`: the same shape with lo₂, hi₂ and count R
6. L·(out − a) = 0
7. R·(out − b) = 0

**Base `maximum(g, a, b)` (base `:583-591`).** Items 1, 2 and 4 as above. Then R' = g − L (an affine expression, not a column), `range(R', b−a)`, and the function returns a + and(R', b−a).

**Base `max_by(g, ka, kb, a, b, out)` (base `:572-581`).**
- `range(L, ka−kb)`
- `range(R, kb−ka−1)`
- L·(out−a) = 0
- R·(out−b) = 0

**New `maximum` (`:628-635`).**
1. g·q(q−1) = 0
2. p = q·(a−b), ungated
3. `range(g, 2p − (a−b))`: g·(v − lo − 2¹⁶hi) = 0, Range[lo] with count g, Range12[hi] with count g, and boolean(g) twice
4. The function returns b + p.

**New `max` (`:612-615`)** is `maximum`, plus g·(out − (b+p)) = 0.

**New `max_by` (`:618-625`).**
1. g·q(q−1) = 0
2. p = q·(ka−kb)
3. `range(g, 2p − (ka−kb) − (1−q))`
4. g·(q·(a−b) − (out−b)) = 0. This has degree 3 standalone. In a group, `valid` lowers to the constant 1, so it stays degree 3 with no auxiliary column.

**`product_step_maximum` (`:638-646`)** is the base `maximum` body, moved verbatim. Its only callers are `rule/product.rs:98-99`.

### Equivalence

Take a row with g = 1. Then q ∈ {0,1} in both encodings.

**`maximum` / `max`:**
- q = 1: the new range value is 2(a−b) − (a−b) = a−b, and out = b + (a−b) = a. This is exactly the base L-branch: `range(a−b)`, out = a.
- q = 0: the new range value is −(a−b) = b−a, and out = b. This is exactly the base R-branch.

**`max_by`:**
- q = 1: the range value is ka−kb and out = a. This matches `le(L, kb, ka)`.
- q = 0: the range value is −(ka−kb) − 1 = kb−ka−1 and out = b. This matches `lt(R, ka, kb)`.

The base inactive branch had count 0 and free limbs. So for each q the set of (a, b, out, lo, hi) the new gadget accepts is identical to the set the base gadget's active branch accepts. This holds as a polynomial identity over the field, with **no assumption on the size of a, b, ka or kb**. Input bounds matter only for the separate question of whether the gadget computes the integer maximum. That property is the same for both encodings.

**Soundness direction (new ⇒ base).** Copy q. Set L = g·q and R = g·(1−q). Copy the new (lo, hi) into the active branch and set the inactive branch's limbs to 0. On the Range bus, the base sends [lo], [hi] and [16hi], and the new sends [lo] on Range and [hi] on Range12. Since hi < 2¹² (Range12), 16hi < 2¹⁶, so the base's extra Range lookups are balanced by raising the free Range16 multiplicities. Change 2 covers the rest. The base booleanity constraints on L and R hold because g and q are boolean.

**Completeness (base ⇒ new)** follows by the reverse mapping. Base booleanity of L and R together with g·q(q−1) = 0 already forces g ∈ {0,1}. I checked the case g = 2 explicitly: it forces q = ½, and the bit constraint then fails. So the new requirement boolean(g) is not stricter than before.

**Ties.** With a = b, either value of q gives range value 0 and out = a = b, in both encodings. In `max_by` with ka = kb, q = 0 gives −1 = p−1 (hi = 30720), which Range12 rejects; the base rejected it through its 16·hi lookup. So the tie must select a, in both encodings.

**`product_step_maximum` exception.** Because the encodings are identical for all field inputs, the stated reason ("nu + 1 may reach 2²⁸") does not make the exception necessary. Keeping it is harmless. See finding I-2.

### Rows with gate 0

On such a row:
- q is free, because its bit check is gated.
- p = q·diff is forced by the ungated product definition.
- lo and hi are free, because the split equation is gated.
- Every lookup has count 0.

`max` places no constraint on `out`. In the base, `out` was also unconstrained, since L = R = 0.

**The one behavioural difference.** On a gate-0 row, the base `maximum` returned a + 0 = a. The new one returns b + q·(a−b), which takes any value because q is free there. This matters only if a result is used outside its own gate. I checked every caller (table below), and none does.

### Call-site inventory

Every circuit call of `max`, `maximum`, `max_by` and `product_step_maximum` at e4aa96f. Bounds are given for completeness; equivalence does not depend on them.

| Site | Gate | Inputs and where they are bounded | Result consumed under |
|---|---|---|---|
| `store.rs:246-248` (LET `maximum`) | g_LET = valid·z_LET | `b.lbr`, `b/d.fvb`, `b/d.lpb`: `range(valid, ·)` on the Expr provider row, `store.rs:137-139`. `body = pred(g, d.lbr)` ∈ [0, 2²⁸). | `max(g_LET, …)` at `:252-254` |
| `store.rs:252-254` (`max`; binary uses G, LET uses g_LET) | G or g_LET | `a.*` as above. Binary `lbr = b.lbr − t` with t = B·(1−z): when b.lbr = 0, t = 0. | `out` is a row input, checked with `eq(gate,…)` |
| `store.rs:313` (Level MAX/IMAX `max`) | kind gate | `a.lpb`, `b.lpb`: `range(&v, lpb)` on the Level provider, `store.rs:282` | `eq` |
| `store.rs:362, 367, 368` (array `max`) | g = valid·snoc | `e.lpb/lbr/fvb` are range-checked on the provider. `plpb/plbr/pfvb` are the prefix's `attr/rest`. These are not range-checked directly, but by induction (`prefix < id`, nil rows forced to 0) they equal one of the bounded inputs. | `eq` |
| `natural.rs:114` | `self.g` = valid | `pred_count`, `count`: NAT `x`, `range(&g_NAT, x)` at `store.rs:181-182` (the rule forces kind = NAT) | `less_than(&g, 0, len)` and `need(NatAdd)` |
| `natural.rs:217-218` | valid | `literal_length` is NAT `x`, as above. The inner result feeds the second call. | `need(NatLogic)` |
| `natural.rs:289-290` | valid | NAT `x`, as above | `need(NatAdd)` |
| `family.rs:1003` | valid | ExprArray `fvb` fields (`field_bound`, `prefix_bound`), bounded inductively as for arrays | `need(LocalsAfter)` and `premise` (`premise_when` with gate g) |
| `simplify.rs:140` (`max_by`) | valid | `ka`, `kb` are `natural` in `docs/rule-fields.json` (lmax-explicit and lmax-offset), so `rule.rs:62` range-checks them | `out` is an input |
| `product.rs:98-99` (`product_step_maximum`) | valid | `nu + 1` ≤ 2²⁸, `nb`, `nv` | `need(NatProductInner)` |

`Rule.g` is never reassigned. A grep for `self.g =` finds nothing. Every rule-side gate is `valid`, which group lowering turns into `sel_i`.

**Verdict for change 1: equivalent.** Both directions hold unconditionally.
- The relation is identical per branch for all field inputs.
- The only difference is the returned value on gate-0 rows, and no caller consumes it there.
- This rests on the condition that every consumer stays under the same gate. It holds today and is documented at `air.rs:627`.

## Change 2: Range12 (`air.rs:578-582`; `vlean-spike/src/kernel/airs.rs:134-157`; `lib.rs:37-38, 141-152, 243`)

**Base (`air.rs:524-529`).** lo, hi and 16·hi are each looked up on Range (bus 0), with count g. g·(v − lo − 2¹⁶hi) = 0.
- hi ∈ [0, 2¹⁶) as an integer, so 16·hi < 2²⁰ < p does not wrap.
- 16·hi ∈ [0, 2¹⁶) then forces hi < 2¹².
- So the base accepted exactly lo < 2¹⁶, hi < 2¹², v = lo + 2¹⁶hi ∈ [0, 2²⁸).

**New.** lo is looked up on Range and hi on Range12, each with count g. This accepts exactly the same (lo, hi) pairs. Nothing else in the circuit read the `16·hi` message. That message existed only to bound hi, and `split` and its consumers are unchanged.

**The table is fixed.**
- `RangeAir` constrains `value` to 0 on the first row, `+1` on each transition, and `2^bits − 1` on the last row.
- With power-of-two heights well below p, n − 1 ≡ 4095 forces n = 4096 and values exactly 0..4095.
- `mult` is a free column provided through `LookupBus::add_key_with_lookups`. This is the same code path as the 16-bit table; only the `bus` field differs.

**Bus index.** `Bus::Range12` is the last variant of `Bus` (`air.rs:175`) with an implicit discriminant (about 150).
- It is distinct from every other `Bus` variant.
- It is distinct from the Poseidon2 buses 1 and 2 (`P2_PERMUTE` is reserved as discriminant 1, `Compress` = 2).
- The kernel proof has no other source of bus indices. `next_bus_idx` exists only in the separate J/L circuits.

**Registration.**
- range16 is at index 0 and range12 at 1. The tables still start at 2, so `IMPORTS_AIR` = 2 and `EXPORTS_AIR` = 3 are unchanged. Poseidon2 now comes last.
- All four of these AIRs are required (`lib.rs:243`).
- The witness side matches: `[None, None] ++ tables ++ [None]`, then `RANGE16_AIR`, `RANGE12_AIR` and `last_mut()` (`witness.rs:1255-1258, 1354-1356`).
- `assign_multiplicities` treats every non-table AIR as always enabled, as before.

**Where the 16-bit Range bus is still used, correctly.**
- `canonical_split` (`air.rs:728-738`): hi goes up to 30720, so it must stay on the 16-bit table. It also uses `max_hi − hi`.
- The `digest_lt` differences (`:750-751`).
- The `nested/publish.rs:481-488` digits.

These are byte-identical to base, and none of them goes through `range`. No three-lookup `range` remains, and no value wider than 28 bits was moved onto Range12.

**Verdict for change 2: equivalent.** Both directions hold unconditionally.

## Change 3: record reuse (`air.rs:527-557`, `rule.rs:32, 86`)

**Cache scope.**
- The cache is `Some` only between `Spec::new_rule` (`rule.rs:32`) and `finish_rule` (`rule.rs:86`).
- All other `Spec::new` users have no cache: stores, hash AIRs, `declaration`, `abstraction_scope_air`, `admission_spans`, admission AIRs and boundary/import openings.
- Only Expr, Level, ExprArray, LevelArray, Slot and AxiomSet are cached.

**Memo key: `(bus, id.normalized(), gate.clone(), N)`.**
- **`normalized`** (`:209-221`) merges coefficients per `Cell` (Local, Next or Public, plus index), drops zeros and keeps the offset. Two affine ids have equal keys iff they are the same polynomial. BabyBear's `Eq` and `Hash` are canonical.
- **The gate** is compared by the derived structural `PartialEq` on the un-normalized term vector. Gates that are equal as polynomials but written differently, or that agree only on valid rows, get different keys and are not merged. This can miss a merge but never creates a wrong one.
- **N** is part of the key, and the bus fixes the field layout.
- **Contiguity.** On a miss, the code inserts `columns.len()` and then pushes exactly N `Record` columns with nothing in between. So a hit's `Local(first + i)` is the same payload.

**Base.** Two calls with the same key produced payloads P₁ and P₂ and two lookups `Expr[id, P₁]` and `Expr[id, P₂]`, each with count g and its own boolean(g). **New:** one payload P, one lookup with count g, and one boolean(g).

**Soundness (new ⇒ base): unconditional.**
- Set P₁ = P₂ = P. Every base constraint on the second copy is then a constraint the new circuit already imposes on P.
- The restored lookup sends the same tuple. When g = 1, its provider row exists, because the first lookup already balanced against it. Raise that row's free `Mult` by 1. This needs no store-id uniqueness.
- The boolean(g) constraint that was removed is a duplicate of the one that was kept.
- The LogUp height bound is enforced by the verifier from the verifying key (`trace_height_constraints`, stark-backend `verifier/mod.rs:111`). Merging only lowers counts.

**Completeness (base ⇒ new).** On live rows (g = 1), P₁ = P₂ holds because the store id is unique:
- `sequence` strictly increases a range-checked seq.
- Expr ids are 4·seq + tag < 2³⁰ < p, with disjoint tags.

On gate-0 rows an arbitrary base witness could have P₁ ≠ P₂, but every use of record payloads in a rule is gated by `valid`. The honest witness fills both copies from `records[(bus, eval(id))]` anyway (`air.rs:805`). So completeness holds.

**Multiplicities.** These are derived from the actual receives (`collect_lookups` / `assign_multiplicities`), so the bus balances only for the multiset that is actually sent.

**Groups.** `Group::new` receives the finished Specs. Merging removes only consumer lookups and their boolean constraints. It never removes a provider `Mult`, a guard, or a constraint that vanishes at `valid = 1`. So `check_multiplicity_guard` and `check_padding` check the same properties as before, on fewer interactions.

**Verdict for change 3: equivalent.** Soundness is unconditional. Completeness rests on store-id uniqueness, which the store AIRs enforce, and in any case holds for the honest witness.

## Change 4: shared binary-expression gadget (`store.rs:128-260`)

**Selectors.** For each kind k of arity 2:
- `z_k = is_zero(valid, kind − k)`, with valid·(diff·z) = 0 and valid·(diff·inv − (1−z)) = 0.
- `g_k = and(valid, z_k)`, ungated.
- `valid` is boolean (`Spec::new`).

On a valid row, z_k = [kind = k] exactly. On a padding row, g_k = 0·z_k = 0. Since the tags are distinct, the g_k are boolean and mutually exclusive on **every** row. `recognized = valid` (`:225`) forces exactly one kind on a valid row.

So G = g_APP + g_LAM + g_PI and B = g_LAM + g_PI are boolean on every row: neither can be 2 or a non-boolean. Each `lookup(…, G)` also asserts boolean(G) directly.

**Base APP/LAM/PI block (base `store.rs:202-233`)**, once per k with gate g_k:

| # | Operation |
|---|---|
| b1 | `lt(g_k, x, id)` |
| b2 | `lt(g_k, y, id)` |
| b3 | `a = record Expr(x)` with count g_k |
| b4 | `b = record Expr(y)` with count g_k |
| b5 | LAM/PI only: `pred(g_k, b.lbr)`, i.e. `is_zero(g_k, b.lbr)` and lbr' = b.lbr − (1−z) |
| b5′ | APP: lbr' = b.lbr |
| b6 | `max(g_k, a.lbr, lbr', out.lbr)` |
| b7 | `max(g_k, a.fvb, b.fvb, out.fvb)` |
| b8 | `max(g_k, a.lpb, b.lpb, out.lpb)` |
| b9 | `AxiomUnion[out.ax, a.ax, b.ax, 0]` with count g_k |

**New block (`composite`, `:231-259`).** Applied once:
- n1-n4: b1-b4 under G.
- n5: z = `is_zero(B, b.lbr)` and t = `and(B, 1−z)`, giving lbr' = b.lbr − t.
- n6-n8: b6-b8 under G.
- n9: b9 with count G.

**One-to-one match.**
- **APP row** (G = 1, B = 0): t = 0·(1−z) = 0, whatever value the free z takes. So lbr' = b.lbr, and n1-n9 are b1-b9 of the base APP copy, term for term.
- **LAM/PI row** (G = 1, B = 1): the zero test is enforced, so t = 1 − [b.lbr = 0]. This gives lbr' = `pred(b.lbr)` exactly, including when b.lbr = 0 (closed body, t = 0) and when it is not (open body, t = 1).
- **FVAR/CONST rows and padding** (G = B = 0):
  - every shared lookup has count 0;
  - every gated equation vanishes;
  - only the product definitions remain (p = q·diff, t = 0), and they are satisfiable;
  - in the base, the three copies were likewise all gated off.

Each row emits the same messages with the same counts as the base copy for its kind (with the change-1 and change-2 re-encodings on the Range lines). The base copies for the other kinds had count 0, so the multiset is unchanged.

**Nothing else moved.**
- Per kind, the following are untouched: field zeroing (`:155-160`), the FVAR/CONST/SORT/NAT/STR/BVAR/PROJ branches, `recognized`, and the provider.
- LET (arity 3) calls `composite(…, None)`. This emits the base LET sequence in base order: lt x, lt y, a, b, lt z, d, `pred(d.lbr)`, three `maximum`s, three `max`s, and the union with `d.ax`.
- Arity 2 never contains LET, and arity 3 never runs the binary branch.

**Counts by hand.** I counted constraints and interactions with each `range` = 1 split + 1 boolean per lookup.
- **Base APP/LAM/PI** (after changes 1 and 2 but before change 4): 3 × (lt 2×(3c, 2i), records 2×(1c, 1i), max 3×(6c, 2i), union (1c, 1i)) + 2×2c for the LAM/PI `pred`. That is 3×(29c, 13i) + 4c = **91c, 39i**.
- **New:** 29c + 2c (is_zero) + 1c (t) = **32c, 13i**.
- **Fully original base** (with the base max = 13c, 6i per call and 3 lookups per range): 3×(50c, 27i) + 4c = **154c, 81i**.

**Degree.** Every expression is affine. Counts are affine sums of selector columns, which have degree 1 like the old single selector columns. The only cubic constraints are G·q(q−1), B·b.lbr·z and B·(b.lbr·inv − (1−z)). `max_by` is not used in this AIR.

**Verdict for change 4: equivalent.** Both directions hold unconditionally.

## Whole-AIR checks

- **Maximum degree.** Still 3. It cannot be exceeded per Spec, as noted in the preliminaries. In groups, the new ungated `and(q, diff)` and the `max_by` payload equation have a constant gate after lowering, so they become `sel·(quadratic)`, of degree 3, with no new auxiliary slots.
- **Columns that became unconstrained somewhere they were constrained before.**
  - On gate-0 rows, the base `maximum`'s implicit result `a + R'·(b−a)` was determined; the new `b + p` is not, because q is free. No consumer reads it there (change 1 table).
  - In `expression-2` on APP rows, the binder zero test `z`/`inv` is free. In the base, the APP copy had no zero test at all, and the LAM/PI copies' tests were free on APP rows. So nothing was lost.
  - I found no other case.
- **Interaction count expressions that changed:**
  - range lookups in `max`/`maximum`/`max_by`: `L = g·q` or `R` became `g`;
  - the `expression-2` binary lookups: `g_k` became `G`;
  - the duplicate record lookups in rule AIRs were removed;
  - the `16·hi` Range lookup was removed and the hi lookup moved to Range12.

  I found no other count changes.

## The rest of the diff under `crates/`

- **`rule.rs` and `rule/product.rs`:** `new_rule`/`finish_rule`, and the rename to `product_step_maximum`. Both are needed for changes 1 and 3.
- **`lib.rs`:** the second range AIR, the AIR order, `air_name` and the required set. Needed for change 2.
- **`witness.rs`:** the trace slots and `range_trace(bits)`. Witness only.
- **`vlean-spike/src/kernel/airs.rs` and `circuit.rs`:** `RangeAir.bus`, with constraints unchanged. The spike toy circuit keeps bus 0.
- **`vlean-plan/src/cut.rs` and `cut/floor.rs`:** cost accounting. Planner only.
- **Everything else** (`tests/*`, `judgment-field-probes.txt`, `vlean-join/src/tests.rs`, `vlean-link/src/tests/audit.rs`) is test code or test pins.

I found no fifth change to the circuit.

## Findings, ranked

There are no soundness or completeness defects. I could not build an accepted-but-wrong row for any of the four changes: in each case the new per-row relation equals the old one, branch by branch.

- **I-1 (low, latent): `maximum`'s result is free on gate-0 rows** (`air.rs:627-635`). In the base it returned `a` on inactive rows; now it returns b + q·(a−b) with q unconstrained.
  - All 10 current call sites consume the result under the same gate (table above), so there is no present issue.
  - Hypothetical future failure: a caller passes the result to an equation or lookup gated by something broader than `gate`. For example, it computes `maximum(&g_sub, …)` and uses the result under `valid`. The prover could then set the result to any field element on rows where g_sub = 0.
  - The doc comment states the obligation. A test or assertion cannot enforce it.
- **I-2 (informational): the `product_step_maximum` exception is unnecessary** (`air.rs:637-646`, `rule/product.rs:98-99`). Its comment gives the reason as "nu + 1 may reach 2^28", but the new encoding accepts exactly the same assignments for all field inputs, including a = 2²⁸.
  - This costs four columns and three interactions per call. It does not affect soundness.
  - The spec review (`phase-d-gadget-specification.md`, finding 1) made the same point.
- **I-3 (informational): the record-cache gate comparison is structural only** (`air.rs:545`). Gates that are equal as polynomials but written differently are not merged. This is conservative, and so safe. It is mentioned only because the task asked about it.

## What I did not check

- **Backend lifting of small traces.** I did not check how stark-backend's SWIRL stacking and lifting of traces shorter than 2^`l_skip` interacts with the 4096-row `RangeAir`'s first-row, transition and last-row constraints. In other words, I did not re-derive that the backend evaluates those constraints on the logical 4096-row trace. This is the same assumption as for the existing 16-bit table and the small rule AIRs.
- **Inventory and pin figures.** I did not verify the DESIGN.md numbers (column, slot and constraint totals, K/L pins, the L ProofShape equation count) or keygen's interning of duplicate constraints.
- **Group re-encoding.** I did not re-check soundness of `group.rs` itself beyond confirming that its inputs and invariants are unaffected.
- **Height bounds.** I did not check the exact `trace_height_constraints` that keygen derives. I only confirmed that the verifier enforces them.
- **Witness ordering.** I did not check `Spec::witness` column-fill ordering for the new columns. It is a completeness matter, and the reviewers covered it.
- **Test fixtures.** I did not check `tests/*` assertions or the probe file.

## Comparison with the committed `phase-d-*` reviews

I read them after forming the view above.
- `phase-d-bounded-maximum.md`, `phase-d-range12.md`, `phase-d-store-records.md` and `phase-d-binary-expressions.md` reach the same conclusions.
- The bounded-maximum review argues soundness partly from input bounds. As shown above, the equivalence does not need them.
- The range12 review's cut.rs nit (Poseidon counted as a small Spec table) was fixed in `ed75903`: it now matches on AIR name.
- I found nothing they missed that affects soundness.
