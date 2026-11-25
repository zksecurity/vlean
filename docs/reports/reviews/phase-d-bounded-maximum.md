I found no soundness or completeness defects in 3a52dd9. It follows the specification in 9f9a3a9 at every point you asked about. I only read code: nothing was built, tested or proved, and no files were edited.

# Review: 3a52dd9 "Check each bounded maximum with one signed difference" against 9f9a3a9

## 1. `max` / `maximum` (`air.rs:558–580`)

**New constraints.** With q = `Smaller(b, a+1)` and p = `Product(q, a−b)`:
- `gate·q(q−1) = 0`, degree 3.
- `p = q(a−b)`, an ungated product definition of degree 2.
- `range(gate, 2p−(a−b))`. This is the gated split `gate·(v − lo − 2^16·hi)` plus three Range lookups with count `gate`.
- `max` adds `gate·(out − b − p) = 0`, and `maximum` returns `b + p`.

**Equivalence with the old encoding.**
- When q=1, the range value is a−b and out = a. When q=0, it is b−a and out = b.
- The old encoding checked the same values on the same branches: `le(left, b, a)` and `le(right, a, b)`, with out = a and out = b. So the accepted active witnesses are identical. q equals the old `choose_a`, which `left`/`right` encoded as gate·q and gate·(1−q).
- Each range lookup now has count `gate` instead of `gate·q` or `gate·(1−q)`. `lookup` emits `boolean(c(1), gate)`, so the gate must be boolean on every row. At every call site it is either `valid` (rules) or a `valid`·zero-test product (store AIRs), so that holds.
- At equality either bit gives a range value of 0 and out = a = b, as the spec says.
- The spec statements all match the code: "Enforce q(q−1)=0 and out=b+p on enabled rows, range-check 2p−(a−b) on that gate", "`maximum` returns b+p", and the witness ordering "choice bit, product, split limbs".

**Bounds.** With |a−b| < R = 2^28 and P > 2R, a negative difference has a residue ≥ P−R+1. Its hi limb is then ≥ 26624, which fails the 16·hi lookup. So the accepted value really is the integer maximum.

**Witness generation.** Columns are filled in push order:
1. `Smaller` reads a and b.
2. `Product` reads q and the inputs.
3. `Low`/`High` read 2p−diff, which only uses earlier columns.

Nested uses evaluate correctly because the returned affine expression only refers to columns that were pushed earlier. These are:
- `natural.rs:217–218` and `289–290`: `maximum(maximum(..), ..)`;
- `store.rs:216–223`: a LET `maximum` result fed into `max`;
- `natural.rs:114`: `less_than(.., length)`.

## 2. `max_by` (`air.rs:564–571`)

**New constraints.**
- q = `Smaller(kb, ka+1)`, which is unchanged.
- `gate·q(q−1) = 0`.
- p = q·(ka−kb).
- `range(gate, 2p − d − (1−q))`. When q=1 this checks ka−kb; when q=0 it checks kb−ka−1.
- `gate·(q·(a−b) − (out−b)) = 0`.

These match the old `le(left, kb, ka)` / `lt(right, ka, kb)` and the out = a / out = b equations exactly.

**Strictness.**
- With bounded keys, the q=0 value on a tie is −1. Its residue is P−1, with hi = 30720 and 16·hi = 491520, so it is rejected and a tie must select a.
- The smallest signed value is −R, when q=0 and ka−kb = R−1. Its residue is P−R, with hi = 26624, so it is also rejected. This matches the spec.

**Payload selection.** It uses one gated product equation with an affine target and no second product cell, as the spec says.

**Degree.**
- The payload equation is degree 3 standalone.
- At the only call site (`rule/simplify.rs:140`) the gate is `self.g = valid`. When the rule is grouped, the group lowering turns that into a constant, so no auxiliary product slot is added (`group.rs:386`).

**Key bounds.** `ka` and `kb` are `natural` in `docs/rule-fields.json` (lines 589 and 656), so `rule::build` range-checks them (`rule.rs:62`). This matches the spec's last table row.

## 3. Product-step exception (`air.rs:583–592`, `rule/product.rs:98–99`)

- `product_step_maximum` is the old `maximum` body, moved verbatim. Both product-step calls use it, and no other site does. That is exactly what the spec's Product-step row and the closing sentence ("Both product-step calls keep their old encoding") require.
- On a disabled row it still returns `a`.

The specification review committed alongside it (`phase-d-gadget-specification.md`, finding 1) argues that this exception is unnecessary. Its reasoning is that the two encodings accept the same witnesses even when nu+1 = R: with nb = 0, both reject the value R on the q=1 branch. The DESIGN text kept the exception and the commit follows the DESIGN text, so this is not a defect. Removing it is your call. If it stays, the doc comment "nu + 1 may reach 2^28" describes the scope restriction, not a behavioural difference.

## 4. Call sites and inactive rows

| Site | Gate | Result consumed |
|---|---|---|
| `store.rs:216–218` (LET `maximum`) | g = valid·z_LET | `max(&g, ..)` under the same g |
| `store.rs:223–225`, `299`, `348`, `353–354` (`max`) | the AIR's g | `eq(g, ..)` |
| `natural.rs:114` | `self.g` | `less_than(&self.g, ..)`, `need` |
| `natural.rs:217–218`, `289–290` | `self.g` | nested `maximum`, `need` |
| `family.rs:1003` | `self.g` | `need(LocalsAfter)`, `premise` |
| `simplify.rs:140` (`max_by`) | `self.g` | none: `out` is an input |
| `product.rs:98–99` | `self.g` | old encoding, unchanged |

- On inactive rows, q is unconstrained and `b + p` has no meaning. No result is used outside its own gate.
- Padding (silent row, all inputs 0): q = `Smaller(0, 1)` = 1, p = 0 and the limbs are 0. The only ungated equation is the product definition, and it holds.
- Group rows of other members: every member constraint is scoped by `sel_i`, so nothing applies there.

## 5. Negative test (`tests/bounded_maximum.rs`)

It runs the real symbolic DAG with the exact Range16 membership predicate and asserts degree ≤ 3.

**Column indices.** `width−4 .. width−1` are q, p, lo and hi in both variants. Neither `max`'s `eq` nor `max_by`'s `polynomial` pushes a column, so the indices are correct.

**Single-cell mutations.** Each one is caught by a local equation:
- valid = 2: count booleanity.
- q = 2: the bit check.
- p+1: the product definition.
- lo or hi +1: the split.
- out+1: the selection equation.
- a/b/ka/kb +1: the split value (2q−1)·diff changes, or the payload equation fails.

Excluding the unselected payload for `max_by` is correct, since that cell is genuinely free.

**Opposite-branch rows.** These are the meaningful test. I checked all six expected outcomes by hand:

| Variant | Keys | Opposite-branch value | Result |
|---|---|---|---|
| `max` | (0, R−1) | −(R−1) | rejected by 16·hi |
| `max` | (R−1, 0) | −(R−1) | rejected by 16·hi |
| `max` | (31, 31) | 0, with out = b = a | accepted, as expected |
| `max_by` | (0, R−1) | −(R−1) | rejected |
| `max_by` | (R−1, 0) | −R | rejected |
| `max_by` | (31, 31) | −1 | rejected, so strictness is tested |

The honest boundary value R−1 (hi = 4095, 16·hi = 65520) is accepted, so the top of the range is exercised positively.

## Findings

No soundness or completeness defects. The remaining points are minor:

1. **Stale figures in DESIGN.md (doc, minor).**
   - DESIGN.md:1994 gives `expression-2` 116 interactions. Each `max` there drops from 6 Range lookups to 3: 9 per kind, 27 across APP/LAM/PI. If 116 was current at 398f744, the count is now 89. The 2^24 height conclusion still holds.
   - Measured widths and interaction counts for the store AIRs and the natural/family/simplify groups will also move: `group-natural-product`'s 948 at DESIGN.md:1990, the per-AIR "…/…/…" inventories in §8.12/§8.13, and the K verifying key pins. Your test and timing run will show which pins fail. The DESIGN figures should be updated in the same change rather than left stale.

2. **Test coverage gaps (nit).**
   - No inactive-row case (gate = 0 with arbitrary inputs and the computed witness) and no group-lowered case. Existing padding and group checks probably cover these indirectly.
   - No adjacent-key `max_by` case (ka = kb ± 1). The tie case already exercises the −1 residue, so this is cheap to add but not essential.
   - Freedom of the unselected payload in `max_by` is implied by its omission from the mutation list but never asserted to be accepted.

3. **Doc comment (nit).** The old `max_by` comment stated the obligation that both keys must be range-checked (§12 item 6). The new comment says "For bounded keys", which is shorter but keeps the condition, so this is acceptable.

4. **Product-step exception (observation, not a defect).** It matches the spec. The committed specification review recommended removing it because the two encodings are equivalent there. That choice remains open for you.
