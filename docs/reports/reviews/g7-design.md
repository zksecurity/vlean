# G7 design review: kernel-order equality emission

Baseline f543221, gate c0bb766, reviewed at the worktree's c0bb766. This was a read-only review: I made no edits and ran nothing beyond `sed` and `grep`.

There is no `emission/reduction.rs`. Emission's reduction lives in `emission/typing.rs` (`reduce_explained`, `reduce_recorded`, `unfold_recorded`), with helpers in `iota.rs`, `projection.rs` and `natural.rs`. That is what I audited.

## Verdict

The anomaly report's diagnosis is right. Emission's `ExprNode::Proj` branch (`equality.rs:266-277`) runs a full delta-normalisation, where the kernel runs `whnf_core(t_n)` (`type_checker.cpp:1181-1184`) and re-enters the comparison. That re-entry lets the equal-head arguments-first check (`:994-1004`) fire.

The prototype fixes the dominant case, but it is not yet "the kernel's order of comparison" as row 102 says. Three more ordering differences are in the same family and remain open: F2, F3 and F4 below. There is also one root-cause gap in how reduction modes are modelled (F1). I recommend that G7 implement F1–F4 together and not ship the prototype as-is.

## Kernel order of `is_def_eq_core` (`type_checker.cpp:1128-1203`) against emission (`equality.rs:109-363`)

| # | Kernel step | Emission |
|---|---|---|
| 1 | `quick_is_def_eq`: equality, success cache, binders, sorts, literals | `a == b`, memo, `prior_equality`, sort and binder cases (`:95-167`) ✓ |
| 2 | `decide` shortcut: `t` closed and `s == Bool.true` gives `whnf(t)` (`:1138-1142`) | **missing** (F7) |
| 3 | `whnf_core(·, false, true)` on both sides, then quick check | `reduce_explained(.., false)` on both sides (`:184-188`) ✓. The mode matches, see F1. |
| 4 | proof irrelevance, once | `tc.infer` + `is_prop` (`:194-197`), but **on every recursion** (F6) |
| 5 | lazy delta loop: offset; `reduce_nat` if closed; step | NatLit/succ (`:198-216`) ✓; string literal (`:217-237`, earlier than the kernel; harmless); arguments-first (`:238-246`) ✓; hint-directed delta (`:247-265`) ✓ |
| 5a | in the step, one side delta and the other a projection application: **reduce the projection side** (`try_unfold_proj_app`, `:972-990`) | **missing**: the delta side is unfolded (F2) |
| 6 | constant with constant (levels), fvar with fvar | earlier level congruence (`:171-179`), cheaper than the kernel; keep it |
| 7 | projection with projection, same index: `lazy_delta_proj_reduction` on the structures **before** reducing (`:1080-1100`, `:1173-1178`) | full reduction of both projections first (`:266-277`); `defeq-proj` (`:297`) is only reached afterwards (F3) |
| 8 | `whnf_core(·, false, false)`, recurse if changed (`:1181-1184`) | full `reduce(.., true)`: the anomaly (F1, and the prototype) |
| 9 | `is_def_eq_app` → eta → eta-struct → string literal → unit-like | unit-like → struct-eta(a,b) → struct-eta(b,a) → congruence → eta (`:278-332`) (F4) |

The port (`tc.rs:1742-2010`) follows the C++ line for line: `try_unfold_proj_app`, the failure cache, `lazy_delta_proj_reduction` and the second `whnf_core(t_n, false, false)` are all there. Every divergence is in emission.

## Findings

### F1 (root cause, high): emission's two reduction modes cannot express `whnf_core(false, false)`
Emission's `delta: bool` covers only two of the three modes the kernel uses:

| Kernel | Emission |
|---|---|
| `whnf_core(e, false, true)`: projection structures via `whnf_core`, recursor majors via `whnf` | `delta = false` (`projection.rs:241` reduces the structure with `delta = false`; `iota.rs:52` reduces the major with `delta = true`) ✓ |
| `whnf_core(e, false, false)`: projection structures via **`whnf`**, no head delta | **no equivalent** |
| `whnf(e)` | `delta = true` ✓ |

The prototype's `proj_head_step` approximates the middle mode only at the head projection. After that it continues with `reduce(mid, false)`, where the kernel continues with `whnf_core(*m, false, false)` (`:494`). So a projection exposed by beta whose structure needs delta stops early. Emission then re-enters `defeq_core` and takes the projection branch again. The result is correct, but it costs extra `defeq-red` and `red-trans` rows and a full `defeq_core` prologue per hop.

The same gap exists in the `whnf_core` hook (`tc.rs:1189-1203`). It ignores `cheap_rec` and `cheap_proj` and always records `reduce(e, false)`. `result_agrees` compares modulo defeq, so the hook passes even when emission reduced less than the port did.

**Fix:** replace `delta: bool` with a three-valued mode `{Core, CoreFullProj, Whnf}`. Key the memo and the stuck cache (`Query::Reduce(e, mode)`, `tc.stuck_reductions`) on it. Use `CoreFullProj` in the projection branch, in `try_unfold_proj_app` (F2) and in the hook when `!cheap_proj`. `proj_head_step` then becomes `reduce(e, CoreFullProj)`.

### F2 (high): one-sided delta ignores the kernel's projection-application preference
At `equality.rs:253-264`, `da = Some, db = None` always unfolds `a`, even when `b` is `inst.1 x …`. The kernel reduces the projection side first. Its comment (`:972-980`) names exactly this case: a term defined by well-founded recursion compared against `instFoo.1 a`.

Emission instead unfolds the delta side until it has no delta head, and only then reaches the projection branch. That is the same failure mode as the anomaly, and it plausibly contributes to family B (`Nat.lor` → `Nat.bitwise` → `WellFounded.Nat.fix.go`). It is unmeasured.

**Fix:** in the one-sided cases, if the non-delta side's head is a projection and `reduce(·, CoreFullProj)` changes it, reduce that side only, then continue.

### F3 (medium-high): projection against projection with the same index reduces before it compares the structures
`app_fn` of a bare `Proj` is the `Proj` itself, so `:266` catches `x.i =?= y.i` before `defeq-proj` (`:297`). Both the current code and the prototype therefore run `whnf` on `x` and `y` first. The kernel first runs lazy delta on `x` against `y`, including arguments-first. If both end at constructors it compares only field `i` (`reduce_proj_core`). Otherwise it compares the reduced structures.

**Fix:** before the projection branch, for `Proj(c,i,x)` against `Proj(c,i,y)`, try `defeq-proj` with premise `defeq(x, y)`. If `x` and `y` lazily reach constructor applications, use `red-proj` on each side plus the field comparison. Only then fall through to F1's `CoreFullProj` step. This uses existing rules only.

### F4 (medium): the final phase runs eta-struct before application congruence
For `S.mk a b =?= S.mk a' b'` on a structure, emission picks `defeq-struct`. That costs two inferences, a type comparison, and per-field `red-proj` and comparisons, where `defeq-app` is cheaper. The kernel tries `is_def_eq_app` first. Unit-like also runs before congruence; that is harmless and often cheaper.

**Fix:** use kernel order: congruence (as an `alternative`), then eta, then struct-eta in both directions, then unit-like. Alternatively, skip struct-eta when both sides have the same constructor head. Keep the "preserve the actual failing premise" diagnostic by remembering the first refusal.

### F5 (medium, time and memory, not rows): speculative branches have no oracle gate and no failure memo
`equal_head_arguments`, `literal_congruence`, unit-like and struct-eta all run as `alternative`s. Each builds rows and then rolls back. The kernel has `failed_before` and `cache_failure` for arguments-first; emission retries the failing attempt on every visit. `literal_congruence` (`:191`) also walks both spines on every `defeq_core` entry, including every lazy-delta hop.

On top of that, `oracle()` (`tc.rs:251`) builds a fresh `TypeChecker` with empty caches on every hook. So each `tc.whnf`, `tc.infer` and `tc.is_def_eq` used inside emission recomputes from scratch, for example in `literal_operand` and `result_agrees`.

**Fixes:**
1. Gate each alternative with the port's boolean. For example, call `tc.is_def_eq_levels` and `tc.is_def_eq_args` first and record only on true. Rows are then emitted only for the branch the kernel took. This is the "decide in the port, record the success" principle applied inside `defeq_core`.
2. Add a recorder failure memo for arguments-first. It must not be poisoned by resource or row-limit errors: cache only `not_applicable`.
3. Keep one oracle checker per declaration instead of one per hook. This is sound because the environment and store are the same.

These matter for the 3-hour, 20 GB census budget even when row counts look fine.

### F6 (low-medium, time): proof irrelevance is re-inferred on every hop
`:194` runs `tc.infer(a)` and `is_prop` on every recursion. That includes every lazy-delta step and every reduction re-entry through `reduced_equality` → `defeq`. Reduction preserves the type, so this is pure excess. Pass a "known not Prop" flag down `reduced_equality`, or memoise on `(a, b)`.

### F7 (low): the `decide` shortcut (`:1138-1142`) is missing
Emission reaches the same result through lazy delta, with more `defeq-red` hops. Add it in both orientations: `reduced_equality` swaps sides (`optional_eq(bn, an)`, `:435`), so emission's orientation does not track the kernel's `t`/`s`. Regression: any `decide` unit, with rows compared before and after.

### F8 (low): `reduce_nat` order and the `has_fvar` guard
The kernel tries `reduce_nat` on either side before each lazy step, only when both sides are closed (`:1056`). Emission tries `try_nat_operation` only on the side it chose to unfold (`delta_step_uncached`, `:482`), with no closedness guard. So on open arguments it calls `tc.whnf` inside `literal_operand` (`natural.rs:47`) just to fail. Add the guard. The order difference is minor.

### Not actionable without a rule change (note for the owner)
- **Beta.** `red-beta` is single-argument (DESIGN.md:1297). The kernel instantiates `m` arguments in one pass, while emission instantiates the body `m` times, giving about 2× `red-beta` and extra substitution rows. Closing this needs a multi-argument beta rule, which is outside "recorder only".
- **22756 substitution overhead.** It is unchanged by any of the above.

## Prototype-specific notes
- **Dead fallback.** For a projection-headed application, the old `reduce_explained(.., true)` reaches the same `try_projection(.., true)` that `proj_head_step` already tried. When the prototype makes no progress, the fallback also makes none. It only fills `left`/`right` with a refusal. Replace it with stuck-refusal capture in the projection step.
- **No memo or stuck cache in `proj_head_step`.** Rows are deduplicated by the provider index (`mod.rs:276-279`), so this does not inflate row counts, but it repeats work. F1's mode-keyed `Query::Reduce` solves it.
- **Environment flag.** `VLEAN_PROTO_PROJ_HEAD` and its `OnceLock` should go: row 102 adopts the behaviour unconditionally.
- **Family C.** 42535 and 3999 under the prototype are unmeasured; memory went over 2.9 GB. They are G7 census risks independent of the anomaly.

## Regression cases

**Unit tests** (synthetic environments, as in the existing `equality.rs` tests):
1. **Anomaly shape.** `p.1 X n =?= p.1 X' n`, where `p.1` reduces to `slow X n`, `slow` is regular and deep, and `X ≡ X'` cheaply. Assert no `red-delta` for `slow` and that arguments-first is used.
2. **F2.** `slow x =?= inst.1 x`, where `inst.1 x ⇝ slow x`. Assert `slow` is never unfolded.
3. **F3.** `(f a).1 =?= (f a').1` with `f` regular and `a ≡ a'`. Assert `defeq-proj` plus `defeq-app`, and no `red-proj` or `red-delta f`. A second case has the structures reach constructors and asserts that only field `i` is compared.
4. **F1.** A nested projection exposed by beta whose structure is a definition (an instance constant). Assert a single `defeq-red` hop, not repeated `defeq_core` re-entries.
5. **F4.** `Prod.mk x y =?= Prod.mk x' y'`. Assert `defeq-app` and no `defeq-struct`.
6. **Refusal parity.** A stuck projection still reports the same `Refusal` once the fallback is removed.
7. **Mode hook.** The `whnf_core` hook with `cheap_proj = false` records a result syntactically equal to the port's, not just defeq.

**Census and invariant checks:**
- **Pins.** 3679 at 77,091, 4055 at 2,541 and 4232 at 46,276 under the prototype. These will move again with F2–F4, so re-pin after the implementation. 22756 should stay at 204,256, and its certificate is a candidate for byte-for-byte identity.
- **Unfold subset.** Per unit, the set of constants with `red-delta` rows must be a subset of the port's `unfolded_constants` (the counter already exists in the patch). `red-iota` per recursor must stay within k × the port's iota count. Make the port counters a permanent feature-gated metric, and have the census flag rows per port step above about 20. That is a direct, durable test of row 101 ("rows comparable with kernel steps").
- **Coverage.** Every unit that produced a certificate at f543221 still produces one, and replay matches the three core fields.

## For the owner
- Row 102 says "follow the kernel's order". Two existing deviations are cheaper than the kernel: level congruence for equal constants before delta (`:171-179`), and unit-like before congruence. I recommend keeping them and documenting them as deliberate in §11.3. Please confirm.
- §11.3 (DESIGN.md:7432-7437) needs rewriting to describe the three reduction modes, the projection preference in one-sided delta, projection-against-projection lazy comparison, and the final-phase order.
