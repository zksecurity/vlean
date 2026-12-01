# The stack spike's toy kernel and native root check

Status: Accepted

## Context

`vlean-spike` is the evidence crate for DESIGN.md section 10.3: a toy kernel circuit and the
aggregation layers built on OpenVM's recursion circuit. Production crates reuse its STARK engine,
its aggregation code, its interaction evaluator and parts of the toy kernel, so its design choices
matter beyond the experiment.

## Decision

Toy kernel rules and encodings:

- Expression leaves carry one field: the de Bruijn index for a bound variable, the constant's slot
  for a constant.
- Every expression message carries `lbr`, the loose-bound-variable range. A node's `lbr` is
  `max(l1, lb2)`, where `lb2 = l2 - [is_lam and l2 > 0]` is the body's range seen from outside a
  binder.
- `Inst(e, x, k) = out` replaces bound variable `k` by `x`. Rules: skip when `lbr(e) <= k` (the
  `lbr` shortcut); `bvar k` becomes `x`; application and lambda recurse, with `k` growing by one
  under a binder. There is deliberately no rule for `bvar j` with `j > k`, so no fact exists for
  such a term; the honest builder panics in that case.
- `red-beta` concludes `Red(app (lam ta b) a, out) @r` from `Inst(b, a, 0) = out` with closed
  subject and closed argument, no judgment premises, and `r >= 1`.
- `red-trans`, `red-head` and `red-delta` form one rule group behind a selector with shared
  interaction slots (trans: two `Red` premises; head: `e = app w1 w2`, `Red(w1, w3)`,
  `out = app w3 w2`; delta: `e = const w1`, `CONST(w1, out)`). Every premise has a strictly smaller
  rank and the conclusion's own rank is range-checked (DESIGN.md section 8.3). The flags
  `check_ranks` and `check_rank_width` exist only to build deliberately broken variants proving
  that the negative tests exercise those checks.
- The import AIR is required, has one row per imported declaration, provides `CONST(slot, value, 0)`
  (imports have admission rank 0) and absorbs the row's core into the `imports` chain. The export
  AIR is required, has one row per exported `Red(e, out, rank)` fact, looks it up and absorbs
  `[e, out, 0, ..]` into the `exports` chain.
- The witness builder is an untrusted toy tracer. Its honest methods build correct derivations;
  its `*_raw` methods push rows without checks so that negative tests can build derivations the
  circuit must reject.

Native root check: `verify_root` mirrors OpenVM's `verify_vm_stark_proof_pvs`. It verifies the
STARK, requires the internal flag 2, compares the kernel, link and join-for-link key commitments,
checks the recursion depth is in `1..=MAX_RECURSION_DEPTH`, and then: at depth 1 the
internal-recursive commitment must be unset (zero) and the proof's own cached commitment must be
the join-for-link key's; at higher depth both must be the recursive join key's. Finally the
statement `(subject, context)` must match.

## Consequences

The toy rules are small enough to reason about exhaustively in the negative tests, while
exercising the same mechanisms (stores, ranks, selector groups, chains, recursion keys) as the
production kernel.

## Code
- `crates/vlean-spike/src/lib.rs`
- `crates/vlean-spike/src/kernel/airs.rs` `ExprLeafCols`, `ExprNodeAir`, `InstAir`, `RedBetaAir`, `RedStepAir`, `ImportAir`, `ExportAir`
- `crates/vlean-spike/src/kernel/witness.rs` `Builder`
- `crates/vlean-spike/src/agg/mod.rs` `verify_root`
