# Review of 56ec9fa: diagnosis and a bounded fix for G6 recorder search

## Verdict

The samples are good enough to pick a fix. Nearly all time goes into speculative iota and projection attempts on terms that are stuck. Each attempt is fully rolled back. Because of rollback, and because "no progress" is never cached, the same work is repeated. With nested stuck terms the cost grows exponentially with depth. The recommended fix has two parts:

1. **Main fix:** a memo of "no progress" reduction results that survives rollback, scoped to one judgments lifetime and storing the refusal reason.
2. **Iota preflight:** move the existing native check in `reduce_recorded` ahead of the recorded iota attempt, using a single-step native recursor reducer.

I recommend against a native projection preflight in this step, and against failure memos for equality.

I ran no builds and edited no files. This review is based on the code at `56ec9fa` and the committed summaries only.

---

## 1. What the samples show

Each run has about 600 samples (50 Hz CPU timer, so about 12 s of CPU) in the `emit` phase.

| unit | native ms | iota `attempt` (`reduce_recorded::{closure#0}`) | `try_projection` | `unfold_recorded` | `instantiate_memo` | `push_fields` | `rollback` |
|---|---|---|---|---|---|---|---|
| 4275 | 2.55 | 578 | 565 | 552 | 291 | 194 | 112 |
| 4285 | 4.44 | 575 | 380 | 181 | 306 | 210 | 86 |
| 34333 | 0.78 | 545 | 121 | 18 | 290 | 203 | 89 |
| 46862 | 5.39 | 567 | 386 | 183 | 338 | 177 | 107 |
| 56673 | 12.26 | 530 | 109 | 20 | 294 | 194 | 108 |

How to read these columns:
- **The iota attempt column.** `attempt::<(u32,u64), reduce_recorded::{closure#0}>` is the only closure in `reduce_recorded` before line 482, so it is `self.attempt(|r| r.record_iota(tc, e))` at `crates/vlean-trace/src/emission/typing.rs:476`. `record_iota` and `record_projection_reduction` are inlined, so they never appear by name. In every unit, 88–96% of samples lie under a recorded iota attempt.
- **Leaf frames are row construction.** The leaves are `Vec<(String, Field)>`/`BTreeMap` build and drop, `validate_rule_shape`, `check_base`, `Providers::fact`, and SipHash on `MemoKey`. Together with `rollback` at 15–19% of samples, this is the signature of rows that are built and then thrown away.
- **Literal arithmetic is not the cause.** `try_nat_operation` appears only in 4275, at 20/600, and not at all elsewhere. DESIGN §10.23 had two hypotheses: "repeated failing attempts" (supported) and "structural unfolding of literal arithmetic" (not supported).
- **The gap to the native kernel is huge.** The native kernel takes 0.24–84 ms per unit; the recorder exceeds 240 s. A constant-factor overhead does not explain that. Repeated or exponential search does.

## 2. Diagnosis: where the repetition comes from

**(a) No-progress results are never cached.** `reduce_explained` (`typing.rs:367-378`) calls `remember` only when `result.1` is `Some` and `stuck == Refusal::Other`. The native kernel caches both outcomes in `whnf_cache` and `whnf_core_cache`. So every `reduce(e, delta)` on a stuck term repeats the whole recorded search.

**(b) Everything computed inside a failed attempt is thrown away.** This includes:
- positive judgments (`Judgments::rollback`, `judgments.rs:25-29`);
- structural memos such as `inst` and `linst` (`Undo::Memo`);
- arrays, provider facts and rows.

Both hot paths do their expensive sub-reduction inside such an attempt:
- `record_iota` reduces the major with full delta (`iota.rs:52`) and only then finds no constructor head (`iota.rs:79-86`).
- `record_projection_reduction` reduces the target (`projection.rs:241`) and only then finds no constructor (`projection.rs:249-265`).

**(c) The delta pass runs the cheap pass first, and both reach the same failing attempts.**
- `reduce_recorded(e, true)` first calls `reduce_explained(e, false)` (`typing.rs:391`).
- For a projection head it then calls `unfold_recorded`, which calls `try_projection(e, true)` (`typing.rs:404-412`, `336`).
- The cheap pass on a recursor application already runs an iota attempt, and that attempt reduces the major with **full delta** (`iota.rs:52`).

Take `P = Proj(X)` with `X = Rec … M` and everything stuck:

```
T(P, true) = T(X, false)  [cheap pass: try_projection(false)]
           + T(X, true)   [delta pass: try_projection(true)]
T(X, false) ≈ T(X, true) ≈ T(M, true)   (the iota attempt always reduces M with delta)
⇒ T(P, true) ≈ 2·T(M, true)  →  2^depth for alternating stuck Proj/Rec nesting
```

Plain projection chains are quadratic. Alternating projection and recursor applications, the usual shape of `match`/`casesOn` on a field of a structure variable, double at every level. This matches the profile: `try_projection` and `unfold_recorded` are nested under the iota attempt frame.

**(d) The judgments cache spans the whole declaration.** Admission recording runs one `record_scoped` and `with_judgments` (`tc.rs:2091`), so a cache added to `Judgments` lives for the whole declaration. The caveat is that it is reset by nothing except its own rollback.

## 3. The options and their effect on refusals and valid derivations

**First, an invariant that frames all of them.** A failed `attempt` restores `Recording` exactly; the rollback tests check this with `assert_eq!(r, before)`. Array ids are reused after rollback. A no-progress path in `reduce_recorded` commits nothing outside attempts: iota and projection run under `attempt`, `try_literal_successor` under `alternative`, and the remaining branches return `(e, None)` without side effects. So **skipping work that would have failed leaves the certificate byte-identical**. Any difference in output must come from skipping something that would have succeeded.

### Option A: no-progress memo for `Query::Reduce(e, delta)`
- **Refusals: exact.** Store the final `*stuck` with the entry and write it back on a hit. `reduce_explained` resets `*stuck` on entry, so the refusal is a function of `(scope, e, delta)` like the result.
- **Derivations: exact.** Given determinism, a hit returns what a recomputation would return, and the recomputation would have left no state.
- **The memo must survive rollback.** If it is truncated with the other judgments, the `(X, false)` entry made inside `P`'s failed `try_projection(false)` attempt is dropped. The `try_projection(true)` pass then recomputes it, and the doubling across attempt boundaries comes back. An entry carries no rank and no row, so keeping it across rollback is sound as long as it depends only on `(scope, e, delta, env, opts)`.
- **Environment caveat.** `family.rs:390/412/464` and `nested.rs:62` change `env.consts` in place. Inductive recording (`certificate.rs:1255`) appears to run without `with_judgments`, so a memo stored in `Judgments` is switched off there by construction. That should be asserted, not assumed.

### Option B: native iota preflight
- The code already runs this check, but **after** paying for the attempt (`typing.rs:479-488`). `record_quotient` already does a native preflight "before spending the row budget" (`iota.rs:194-202`), which is a precedent.
- **Derivations.** Behaviour changes only when the native kernel says the term is stuck but the recorded iota would have succeeded. The recorder's major reduction mirrors native `whnf`, and it is weaker on theorems (it refuses to unfold them). So this case should be zero, but it has to be measured.
- **Refusals.** When the native kernel says stuck, the attempt's refusal (in practice `TheoremUnfolding` from reducing the major) is no longer computed. `StructureEtaMajorMismatch` cannot be lost: it implies the native kernel eta-expands the major and reduces, so the attempt still runs. `NatOperation` and `NatSuccLiteral` are only set in `defeq_core`. The losses can only turn a failing unit's label from `uncovered/theorem-unfolding` into `recorder-defect/other` in vlean-coverage (`main.rs:214-223`). Successful certificates are unaffected. With A in place the label could be kept by computing it once, but I would accept and disclose the relabel rather than add machinery.
- **Use a single-step predicate.** The current post-check calls `whnf_core(e, false, true)`. That call continues reducing the right-hand side and is **not** cached, because `cheap_proj` is true (`tc.rs:1256`). Use a single step instead: `reduce_recursor(e, false, false).is_some()`. Its `whnf(major)` call is cached in the oracle checker, which lives for the whole declaration. With `cheap_rec = false`, `reduce_recursor` uses full `whnf` on the major whatever `cheap_proj` is, so the predicate equals the current one.

### Option C: native projection preflight
This is the same idea for projections, but there is **no existing native post-check to mirror**, so it would be new pruning. The recorder's strategy also deliberately differs in its order of cheap and delta steps (`typing.rs:388-390`). Once A and B are in, projections nested inside stuck iota attempts are skipped, and repeats are memoized. Defer C until metrics show that first-time failed projection attempts still dominate.

### Option D: failure memo for `defeq`
`defeq` and `defeq_core` take at most 18/600 samples. The native kernel's `failure` set has no recorded counterpart, but the profile does not justify one now.

## 4. Recommended fix

**Part 1, in `crates/vlean-trace/src/emission/judgments.rs` and `typing.rs`:**
- Add `stuck: HashMap<Key, Refusal>` to `Judgments`, with `Key = (Vec<N>, Query)`. It is **not** touched by `Judgments::rollback`, and it lives as long as `with_judgments`.
- In `reduce_explained`, after the positive lookup, a `stuck` hit sets `*stuck = cached` and returns `Ok((e, None))`.
- After `reduce_recorded` returns `Ok((out, None))`, `debug_assert_eq!(out, e)` and insert `(scope, Reduce(e, delta)) → *stuck`.
- Never insert on `Err`. Operational errors, including the row limit, must keep propagating.
- `Judgments` derives `PartialEq`, so any test that compares whole recordings inside `with_judgments` needs either a manual `PartialEq` that ignores `stuck` or an update.
- Optional, still exact: also memoize `Err(e) if e.is_not_applicable()` from `reduce_explained`, storing a clone of the error, so that repeated gap errors caught by outer `alternative`s fail fast. That turns a deadline into a measured limiting operation, which is what G6 needs. Before doing this, list the `not_applicable` sources reachable from reduction and confirm each depends only on `(e, env, scope, opts)`.

**Part 2, in `tc.rs` and `typing.rs:476-496`:**
- Add `pub(crate) fn recursor_step(&mut self, e: E) -> R<Option<E>>` as a thin wrapper over `reduce_recursor(e, false, false)`.
- In `reduce_recorded`, when the head is a `Rec` or `Quot` constant and `tc.recursor_step(e)?` is `None`, return `Ok((e, None))` **before** the attempt.
- Otherwise run the attempt as now. On `not_applicable` it then always returns `Err(error)`, because the native kernel reduces.
- Delete the old post-check so the native check runs once.

**Counters (`recorder-metrics`), part of the same change:**
- reduce memo hits, misses and entries;
- iota preflight skips;
- in a shadow mode, iota attempts run anyway after a native "stuck": count successes (must be 0) and refusals other than `Other` that were discarded;
- rows pushed and then rolled back.

**Tests:**
- A negative memo entry survives the rollback of the enclosing attempt; positive judgments do not.
- On a hit, `*stuck` is restored (`TheoremUnfolding` with `unfold_theorems: true`).
- A row-limit error is never memoized.
- The quotient eliminator path is unchanged.
- An exponential fixture: alternating stuck `Proj`/`casesOn` nesting at depth about 12, with a bound on row attempts.

**Acceptance, matching the ROADMAP G6 wording:**
- Certificates are byte-identical on the 24 saved small recordings and the six G4 controls. Byte identity is the strongest available check here, and the invariant in §3 predicts it. Any difference must equal the shadow counter's "native stuck, recorded success" count, which should be zero.
- Replay every changed result against the pinned export with equal core.
- Re-run all 17 deadline units. Each must finish within 240 s or have a profiled limiting operation.
- Diff refusal labels on the failing units and disclose any relabels in DESIGN §10.24.

## 5. Caveats on the evidence in 56ec9fa

- **Sampling window and load.** Each profile covers only the first 12 s of CPU under the 12 s deadline, at a load average of about 6. The 240 s runs may sit in a different phase later. One full-length sample of the longest unit (3564 or 7993) after the fix would confirm the change.
- **Inlining.** Attribution through closures works, but it is fragile. For the measurement build, use `#[inline(never)]` on `record_iota` and `record_projection_reduction`, or frame pointers.
- **Reproducibility.** The commit lacks the raw `.pcs` files, the `symbols` file, a binary hash and the command line. `summarize.py` cannot be re-run from what is committed. Record at least the binary hash, the commit and the driver invocation next to `small.ndjson`.
- **Rows lack names.** The ndjson rows carry an index but no declaration name. Add it to help cross-reading with DESIGN §10.23.
- **Micro-costs.** SipHash on `MemoKey` and a `scope.clone()` on every `lookup` cost about 5–7%. These are real but constant-factor; leave them until after the algorithmic fix ("naive first").
