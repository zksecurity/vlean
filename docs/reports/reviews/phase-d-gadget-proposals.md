I've reviewed all four proposals against commit 398f744. I only read code and DESIGN.md. Nothing was built, tested or proved, since `target/STEP1-VERIFY-RUNNING` exists. All four look sound. The real hazards are one behaviour change in `maximum` when its gate is zero, one premise that was never checked directly, column and bus ordering, and a lot of pins that will change.

## (1) Gated max: `p = q·(a−b)`, `out = b + p`, one `range(2p − (a−b))`

**Why it's sound.** When `q` is boolean, the single range check equals `range(a−b)` for `q=1` and `range(b−a)` for `q=0`. Those are exactly the two checks the current `max` makes (`air.rs:559`), and `out = b + p` gives the same selection. The new constraint set is the old one with the two range checks merged into one. So it doesn't need any new premise: `a` and `b` must still be range-checked (checklist item 6), as they are today. On cost, the `left`/`right` product pair and one full range check (Low, High and three lookups) become one product. Degree stays within 3, standalone and in groups.

**Strict `max_by` (`air.rs:572`).** A tie has to pick `a`. The merged check needs a `+q` term: with `d = ka−kb` and `s = q·d`, use `range(2s − d + q − 1)`. That gives `d ≥ 0` when `q=1` and `kb−ka−1 ≥ 0` when `q=0`, so `q` is unique and a tie selects `a`. Two hazards:
- **Two products are needed.** The only call site, `rule/simplify.rs:140` (forms `explicit`/`offset`), compares level offsets `ka`/`kb` but selects level identifiers `a`/`b`. It needs `s = q·(ka−kb)` and a second product `q·(a−b)` for `out`. It still saves one range check and one product.
- **The keys were never directly range-checked.** `ka`/`kb` come from `LOffset` (`simplify.rs:37–42`), which is built up `0, k+1` along the `succ` chain. They are bounded only by an induction on level-id order. That predates this change and the merged gadget doesn't make it worse, but the "keys must be range-checked" premise in the doc comment isn't literally met. Either the proposal should say this, or add a range check to the `LOffset` provider.

**Behaviour change in `maximum` (`air.rs:584`).** Today it returns `a` when the gate is zero. With `out = b + q·(a−b)` and `q` boolean only under the gate, a gate-zero row lets `q` take any value, so `out` is unconstrained. Every current caller uses the result only under the same gate:
- `store.rs:216–218` (LET)
- `natural.rs:114, 217–218, 289–290`
- `product.rs:98–99`
- `family.rs:1003`

So it is sound today, but the doc comment should state it. Cheaper still, make `boolean(c(1), q)` ungated. The `Smaller` column is always 0 or 1, padding rows satisfy it, and in a group it becomes `sel·…`. Then `out ∈ {a,b}` on every row.

**Eligible sites and bounds:**
- `store.rs:223–225` (APP/LAM/PI/LET): inputs are record fields the providing row range-checks. `pred` and nested `maximum` keep them bounded.
- `store.rs:299` (level `lpb`): range-checked in the provider.
- `store.rs:348/353/354` (array `attr`): bounded by induction, since nil rows are 0, each entry is range-checked and `out` is one of the inputs. The merged gadget keeps "out is one of the inputs", so the induction still holds.
- `maximum` call sites: all inputs are literal lengths (range-checked NAT `x`), `nu+1`, array bounds, or earlier maxima.

`less_than` (`air.rs:547`) has the same two-sided shape as `max_by` and could be merged the same way. Its callers are in `literal.rs`, `shift.rs`, `natural.rs`, `product.rs` and `recursor.rs`. That would be an extension to the proposal.

**Not eligible:**
- `canonical_split` / `digest_lt`: 31-bit limbs on the 16-bit table, not `range`.
- `sequence` / `pair_sequence` / `digest_key_sequence`: transition orderings.
- `one_of`: identifier disjunction.

**Ordering hazard.** Witness columns are evaluated in push order. `q` (the `Smaller` column) and `p` (the product column) must be pushed before the Low/High columns that read `2p−…`. `and()` before `range()` does this naturally; write it down anyway. For `max_by`, the `Smaller` column must stay `Smaller(kb, ka+1)`.

## (2) A 12-bit provider for range28's `hi`

**Why it's sound.** For `hi < 2^16`, `16·hi < 2^20 < p` never wraps, so "`hi ∈ T16` and `16·hi ∈ T16`" holds exactly for `hi ∈ [0, 4096)`. One lookup into a pinned 12-bit table accepts exactly the same values. Each `range()` call goes from 3 lookups to 2, and the `value < 2^28` bound is unchanged.

**Hazards:**
- **Separate bus.** It must use a new bus index. Sharing index 0 would let 16-bit values pass as `hi`. Index 1 is reserved for the spike Poseidon2 AIR's unused permutation bus. `RangeAir` hardcodes `bus::RANGE`, so it needs a bus parameter.
- **Pinned table.** The table needs the same first/transition/last pins as `RangeAir`. The pin `last = 2^12 − 1` also fixes the height at 4096.
- **Required AIR.** It must be registered as required (item 3).
- **Only `range()` changes.** These stay on the 16-bit table:
  - `canonical_split`: `hi` reaches about 30720.
  - `digest_lt` differences.
  - `nested/publish.rs:481–488` digit checks.
- **Fixed cost.** It adds one AIR. K's 224 AIRs is still under the 256 limit, but the AIR count is already over the app-preset assumption (§3.1, §11.10). Compare the saving of one lookup per `range()` call against that fixed per-AIR cost.

**Pins and tests that move:**
- AIR order. `witness.rs:1353` puts `traces[0]` = range and `traces[1]` = Poseidon. `collect()` prepends `[None, None]`. `lib.rs:139` lists the range AIR. `vlean-spike/kernel/circuit.rs:82` lists the required indices.
- The K verifying key and every K pin. This flows through to link/join; the `vlean-join` tests build the frame with `RangeAir`.
- The plan cost model, `vlean-plan/src/cut/floor.rs:139` (`tables.insert(0, 65536)`).
- Tests that expect `Bus::Range` to be the failing bus: `judgment_boundary/direct.rs:253–257, 279–281` (`1<<28` will now fail on the 12-bit bus), `judgment_boundary.rs:74, 396, 544, 575`, `nested.rs:366, 497`, `negative_nat_certificates.rs:125` (expects Range to be the only bus) and `tests.rs:823`.
- `string.rs:856` and `natural_mutations.rs:225` scan Range lookups for values below 2^16. They still pass, but they no longer cover `hi`.

There is a variant with no new AIR: drop the plain `hi` lookup and keep the `16·hi` one. That widens the bound to about `2^28 + 2^16` and makes the split non-canonical. It breaks the exact-`2^28` tests and claims, so I wouldn't recommend it without your sign-off.

## (3) Deduplicating Expr records (identical normalized id and gate, within one rule)

**Why it's sound, without needing a unique provider.** The merged system is the old one plus equality of the two payloads, minus a lookup identical in message and count to one that stays. So soundness can't get worse. Completeness rests on unique keys, and those hold:
- `Bus::Expr` is provided only at `store.rs:244`.
- `id = 4·seq + arity`, with `seq` strictly increasing and `id` range-checked, so ids are unique across all four arities.
- The witness already fills both copies from `records[(bus, id)]`, so honest values agree.

**Multiplicity and padding.** Provider multiplicities come from `collect_lookups` over actual traces, so they drop automatically. Silent padding is unaffected: the padding row's counts stay zero, and its record columns may hold the values of whatever record has id 0, as they do today. `check_padding` checks only constraints and counts.

**Projection and extension.** Both kinds of use are fine. Plain field reads (`expression(..).lbr`) and `ex()` uses that add kind/field equalities can share the same columns, because the extra equalities apply to payloads that already agree. The biggest win is `rule.rs:45`. It records every schema `Expression` field under `g`, and nearly every `ex(self.n(name), …)` or `expression(&self.g, self.n(name))` in rule code repeats it. For example, in the cursor form at `projection.rs:83`, `expression(body)` probably duplicates the header record of `body`, assuming `body` is a schema field.

**Hazards:**
- **Normalize `E` first.** `E`'s `Add`/`Sub` don't merge like terms, so keys must be canonical: merged terms, zeros dropped, sorted. Ids such as `index − params` and `np + index` appear.
- **Key on bus, id and gate together.** If only `id` is used, a record under a narrower gate (`has`, `more`, `read`) would inherit a wider-gated lookup. That only adds constraints, so it stays sound, but it can hurt completeness when the narrower-gated id is garbage on the wider gate's rows.
- **Scope.** Keep the cache per `Spec`, and inside a group per member. The pool is reassigned per member anyway.
- **Documentation.** DESIGN §8.12/§8.13 lists per-AIR widths and interaction counts ("…/…/…"), and the K verifying key is pinned. Those all move. `bus_roles` and interaction-order tests may also need updating.

## (4) Sharing the APP/LAM/PI gadgets in `expression-2`

Write `G = g_APP + g_LAM + g_PI` and `binder = g_LAM + g_PI`. Each `g = and(valid, is_zero(kind−k))`, with the `is_zero` gated by `valid` and kinds distinct, so at most one is set. `G` is therefore boolean and is a valid lookup count; the `boolean(c(1), G)` that `lookup()` emits has degree 2. Shared under `G`:
- `lt(x,id)` and `lt(y,id)`
- the two `Expr` records
- the three `max` gadgets
- the `AxiomUnion` lookup `[ax, a.ax, b.ax, 0]`

`extra_ax` is 0 for all three kinds, so axiom semantics are unchanged. LET and PROJ live in `expression-3`, so they're out of scope.

**Binder decrement.** Take `z = is_zero(·, b.lbr)` and `b_lbr = b.lbr − dec` with `dec = and(binder, 1 − z)`. That is `pred` (with `pred(0)=0`) on LAM/PI and the identity on APP.
- `E` is linear, so `binder·(1−z)` has to be a product column. That's one product replacing two per-kind `pred` pairs.
- `is_zero` can be gated by `binder`. On APP rows `z` is then free but multiplied by `binder = 0`. Gating by `G` also works.
- Degree: `binder·b.lbr·z` is 3. `G·(out − b − p)` and `G·(split)` are at most 2.
- `expression_*` uses `sequence`, which reads the next row, so it is never grouped. No auxiliary-slot issues arise.
- Column order: `z` and `dec` must be pushed before the `max` gadget's Low/High columns that read `b_lbr`.

**Optional extension.** FVAR also does `lt(y,id)` and `expression(y)`. The y-record and `lt` could be gated by `G + g_FVAR`. FVAR's own checks (`a.lbr = 0`, `a.fvb ≤ x`, attributes) must stay under `g_FVAR`. That goes beyond the proposal.

**Pins.** The expression-2 width and interaction count change, and with them the K verifying key and the inventory figures in DESIGN.

## Common to all four

Each proposal changes K's verifying key and therefore every downstream K/link/join pin. Mutation tests that look for a failure on a particular bus need updating, at least under (2). The DESIGN text should give each gadget's precondition explicitly:
- range-bounded inputs;
- `q` boolean, and whether it is gated;
- the `maximum` behaviour on gate-zero rows;
- dedup keyed by (bus, canonical id, canonical gate).

I'll review the actual DESIGN.md text when you send it.
