# Independent review record: B2: join implementation

Reviewer: Claude Opus 5.5, started by the coordinator as a separate read-only agent with no access to the worker's conclusions. Commit reviewed: `3dc21a2`. Date: 2026-11-19 to 2026-11-20. The text below is the reviewer's report, unedited. File and line references are to the reviewed commit.

---

I found no soundness defect in the B2 join circuits or the native root check. The real problems are in the root API (it trusts caller-supplied pins), in two tests whose proofs are never verified, and in a refactor inside vlean-link's trace generator. All references are to the frozen checkout at 3dc21a2.

## Soundness (an invalid statement could be accepted)

None found in the circuits or in `verify_transition`.

**1. AIR versus §10.11.** I compared every constraint and interaction line by line.
- **AIR 0** (`air.rs:94-182`): matches. The flags v,l,j,u,h are boolean. On a padding row, h = −(l+j+u) being boolean forces l=j=u=0. The prefix-only v, i ∈ {0,1}, the `next.child[0]=f` transition and the three profile equations are all present. All 7×16 copy/zero equalities, the cache expression and the pre-hash expression are there, and every receive is gated by v.
- **AIR 1** (`air.rs:184-258`): matches. t,u,a and their sum are boolean, first v=1, next sum zero. Child 0's PVs are received on v and child 1's only on t, with consistency on both indices. The zeroing rules, V=A0 on t+a, both Double sends and the bytes plus the root Item send are present.
- **AIR 44** (`air.rs:275-332`): matches. n = m+q−1+branch, which equals 1+branch+U(lb)+U(rb) ≥ 1. Child sizes are bytes and at least 1, so the sum is at most 2^25.
- **Paths** (`vlean-link/src/air.rs:334-433`): the Path bus is at base+2, Double at base+4 and Item at base+5 in all three tables. Message field orders agree.

All counts are boolean with weight one, padding rows have zero counts, and no live field reaching a message or public value is free. The cache halves p.L, p.J0 and p.J are left free when introduced (`air.rs:141-151`), as specified. Each is checked later by the parent's actual-cache receive or by the native pins.

**2. Witness attempts** (all failed):
- (a) Two-child mode with one proof, or one-child mode with a second proof: with continuations enabled the stock `PublicValuesAir` sends each PV twice; one copy is consumed inside the verifier, and the second has no receiver except AIR 0 and AIR 1. `UnsetPvsAir` is disabled (num_pvs=0), so unconsumed AIR-1 PVs leave the bus unbalanced.
- (b) and (c): both folds use the same `dir`, `sibling` and `r` columns, and the terminal row checks A=T and B=S.
- (d) Rearrange: an empty item is forced to E; an open item sends exactly one Path to T; T is carried unchanged from B0. Item indices make identical demands need separate provisions, and strictly decreasing sizes rule out cycles and detached subtrees.
- (e) Output `before` is A0, the folded V, and A0 respectively in the three modes.
- (f) Node hashing: the direction bit orders the children before absorption, and the intermediate digest is the output of the first lookup.

**3. Key authentication.** The four child profiles behave as specified:

| Child | Copied pairs | Zero pairs | Actual cache compared with | Pre-hash received | Output flag / depth |
|---|---|---|---|---|---|
| L | K | c.L, c.J0, c.J; p.J0, p.J | c.K.cache | p.L.pre | 1 / 0 |
| J0 | K, L | c.J0, c.J; p.J | c.L.cache | p.J0.pre | 2 / 1 |
| J, depth 1 | K, L, J0 | c.J | c.J0.cache | p.J.pre | 2 / 2 |
| J, depth 2 | all four | none | c.J.cache | p.J.pre | 2 / 2 |

- A child kind cannot be mislabelled: f is tied to the child's own forced PV0, and its pre-hash is pinned at the root.
- Different kinds are rejected by the `next.child[0]=f` transition (`air.rs:124`). Mixing depths 1 and 2 is allowed, as specified.
- Nothing counts joins.

**4. Native root** (`root.rs:102-167`):
- It maps (1,0), (2,1), (2,2) to J0/J0/J and the actual caches L/J0/J, and checks the key's pre-hash against the layer pin.
- It requires exactly one cache, at AIR 3; checks K and L always, J0 at depth ≥1 and J at depth 2, with zeros elsewhere; checks both roots; then verifies the STARK under the trusted VK.
- A link proof is rejected by the PV layout check and by the flag check.

## Completeness or robustness

1. **Caller-supplied pins** (`root.rs:26-33,141-159`). `ExpectedKeys` is a public struct with public fields. `verify_root` only checks the layer pin's pre-hash against `j0`/`j`. A caller who fills `pins.kernel` or `pins.link` from the proof's own PVs gets a proof of an arbitrary K' accepted. Fix: derive `link`, `join_for_link` and `join_recursive` inside `verify_root` from `j0.child_pin(0)`, `j.child_pin(1)` and `j.child_pin(2)`, and store the kernel pin in `JoinKey` at `generate_keys`.
2. **`expected_keys` does not bind the kernel** (`lib.rs:223-238`). It checks `link.pk.vk_pre_hash == first.child.pre_hash`. K's DAG enters L only as cached trace, so I believe a `LinkProver` built for a different K' with the same frame would likely pass and supply K's pin. I did not confirm this by building one. Fix: compare `link.kernel_pin()` against a pin recorded in `generate_keys`.
3. **`verify_theorem`** (`root.rs:76`) does not tie its `root` to a verified proof, so the caller must pass the same `expected`. Fix: return the verified root from `verify_root`, or combine the two calls.
4. **Key generation.** `check_frame` (`lib.rs:178-213`) compares interactions only by (bus, length, weight) and constraints only by count. It does not check §10.11's claim that the two keys' AIR 0/1/42–44 DAGs differ only in F. This is harmless for soundness: both DAGs are pinned and the byte-identical rebuild at `lib.rs:152-155` covers J. The `need_rot` rotations flag is in `params`. The `check_param_compatibility` assertions abort key generation. Pre-hash distinctness is checked. Nothing else is compared too loosely.
5. **Trace generator versus AIR**: no column is filled in a way the AIR does not force, apart from the by-design introduced cache halves. `req.bytes` masks to 24 bits silently, which is unreachable because items are capped at 2^19.

## Tests

- **Stated reasons hold.** Fixture tests compare the exact set of failing AIRs and buses, and the backend outcome is matched specifically. In the reversed-links real test, the buses balance because the 66 L metadata limbs are identical across links, so only AIR 42 fails, as stated.
- **Unverified proofs.** The "independent libraries on a common base" proof `combined` (`tests/tree.rs:478-480`) and the nonempty unary Replace `moved` (`:518`) are only proved and their PVs compared. `engine.prove` checks only the LogUp sum, not the constraints. As a result:
  - a two-child Replace with a nonempty path is never verified under a real key anywhere;
  - a direction-1 Replace fold is never verified either (the measured 256-level run uses only direction 0, `measure.rs:99-103`);
  - the cycle proofs (`:437-444`) are rejected at the root check before any STARK check, so their correctness is not established.

  Fix: call `verify_root` with `Before::Closed`, or `engine.verify`, on each.
- **The 257-join chain** is the `measure` example (`measure.rs:31-78`), not a cargo test. It uses real proofs, each passing `verify_root` (STARK and all pins) under regenerated keys. It covers only empty-path unary lifts at depth 2 of the statement E → Eq-block root.
- **Single-deletion check** (`tests.rs:282-357`). It asserts that the generated DAG's nonzero residuals and active signed messages equal a hand-written oracle as multisets on four windows, and that removing any one of 940 entries changes them. That checks transcription against the oracle; I checked the oracle against §10.11 by hand and found it matches.
- **Missing cases:**
  - two children of different kinds (only the single-deletion check covers the transition);
  - Rearrange with an altered child `after` root at the PV boundary;
  - a full-bus check of mode-bit mutations (only AIR 1 equation counts are checked, `negative.rs:383-399`);
  - two simultaneous mode bits;
  - a genuinely different circuit for the frame and rebuild tests (they mutate key structs instead).

## Scope

- vlean-circuit, vlean-trace, vlean-refcheck, vlean-cert, vlean-import, vlean-hash, vlean-spike and vlean-coverage are untouched.
- `vlean-link/src/air.rs` is unchanged.
- **Contrary to the brief, `vlean-link/src/trace.rs` changes the link's trace generator** (diff around lines 201-225). The anchor rows are now built by the new `double_path_trace`, with `before` computed as fold(anchor) and then checked equal to `context`. It also adds a 256-level check and makes `bytes` public. The rows match the old output whenever generation succeeds, but this is a generator change.
- `lib.rs` changes only its exports.

## Documentation

- §10.13 says "real proofs cover asymmetric paths … both lifts". The nonempty Replace paths are not verified (see Tests).
- §10.11 says J0's pair is checked "for flag 2"; the code checks depth ≥ 1, which is equivalent.
- The split between `verify_root` and `verify_theorem`, and the trust placed in `ExpectedKeys`, should be stated in the public docs.
