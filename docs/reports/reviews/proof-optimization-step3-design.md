# B (deterministic traces) and C (faster interaction counting): design review at e4aa96f

This review only read and reasoned about the code. I ran no builds or proofs, edited nothing, and none of the proposals below changes a circuit, a parameter, a key or a pin. The worktree HEAD is 3677f02, which differs from e4aa96f only by adding `docs/reports/proof-optimization-step1-verification.md`. All cited source files are byte-identical to e4aa96f. Line numbers refer to that tree. Dependency sources were read from the pinned checkouts: stark-backend `a6b4761` (tag v2.1.0) and openvm `df4e8c5`.

## Summary

1. **K trace nondeterminism has one root cause.** `LookupCounts` is a `std::collections::HashMap` with a random seed per process (`crates/vlean-spike/src/interactions.rs:32`). `messages_on_bus` (`:133`) returns its keys in iteration order. That order sets the row order of three tables: `abstraction-scope`, `axiom-union` and `axiom-subset` (`witness.rs:1339-1347`). All three AIRs use only their own row: no next-row columns and no sequence constraints (`axiom.rs:107-182`, `rule.rs:1513-1525`). Their row *sets* do not depend on request order. So sorting the requests canonically changes only the cell order inside these three tables. Heights, padded cells, keys and pins stay the same.
2. **Interaction counting does about four full passes where one would do.** It runs `collect_lookups` three times over every trace, then `assign_multiplicities` once more. Each pass evaluates the AIR's whole constraint graph, allocates a buffer for every row, and hashes `Vec<F>` keys with SipHash. `assign_multiplicities` also clones every provider trace. Incremental counting, evaluating only the nodes interactions use, skipping work on rows where every count is zero, and folding identical padding rows can all reproduce today's output exactly. Parallel counting can reproduce it exactly too, because field addition is exact and commutative.
3. **Join proof bytes are nondeterministic even with fixed children and a deterministic K trace.** The pinned source has two independent causes: proof-of-work grinding with `find_any`, and a `std` HashMap that sets row order in the recursion verifier's EqBits AIR. In a real pipeline, nondeterministic children add a third cause. Details are in §4.

## 1. Where the order comes from today

| Location | Container | Run-to-run deterministic? | Affects |
|---|---|---|---|
| `interactions.rs:32` `LookupCounts` | `std::HashMap` (RandomState) | **No** | Row order of `abstraction-scope`, `axiom-union` and `axiom-subset` through `messages_on_bus` |
| `witness.rs:290` `hashes.values` loop | `FxHashMap` | Yes (fixed hasher, same insertion sequence) | Order of digest-*, open-expression-* and block-digest rows |
| `witness.rs:340` `hashes.chains`, `:348` `block_indices` | `FxHashMap` | Yes | Order of digest-level-list and block-index rows |
| `witness.rs:1071` export `powers` | `FxHashSet` | Yes | Order of powers-of-two rows |
| `family_axioms.rs:130` nested `segments` | `FxHashMap` | Yes | **The ids of interned axiom sets** (`intern_union` assigns `self.sets.len()`) |
| `witness.rs:1286` Poseidon inputs | sorted and deduplicated | Yes | — |
| `assign_multiplicities_where` | (AIR, row) order | Yes, given deterministic traces | Which provider row receives a count |

The FxHash rows are deterministic only as long as the hasher stays the same. A `rustc-hash` upgrade, or a change in insertion order, would silently produce a new trace baseline. That is not a correctness problem. Making them hasher-independent is optional; it is under B4.

**Why permuting the three tables is safe.**
- **`scopes`** walks the chain (id,d)→(prefix,d+1)→… until it reaches a pair already in `seen`. Each chain depends only on its start, so the union of emitted pairs does not depend on request order.
- **`subsets`** deduplicates on (src,a,b,c,count) and walks count…0 deterministically. Its `continue` guards look only at the request and `self.sets`.
- **`unions`** emits one row per request, and the requests are distinct map keys.

In all three, the row count is unchanged, so `height()` and padding are unchanged. Every provided message is unique within its table, so `assign_multiplicities` still assigns each count to exactly one row.

## 2. B: deterministic traces

- **B1, the minimal change.** Make `messages_on_bus` return messages in canonical order, sorted by `(m.map(as_canonical_u32))`. Also switch `LookupCounts` to `FxHashMap` so that iterating it anywhere else, such as diagnostics that use the retained counts, is reproducible too. This is the whole fix for the cell digests recorded in the README "Witness identity" table. It sets a new trace baseline once; per the analysis above, nothing else changes.
- **B2, keep the order a property of the API.** Document that `messages_on_bus` returns messages sorted. Have `scopes`, `unions` and `subsets` debug-assert that their input is sorted, so a later move back to unordered iteration fails tests rather than silently bringing nondeterminism back.
- **B3, acceptance check, nothing new to build.** Run the existing `trace_bytes.rs` digest twice per certificate on 3679, 3949 and both PhaseA certificates, with `RAYON_NUM_THREADS` set to 1 and to 16 (the second setting matters once C4 lands). The digests must match. Then:
  - prove and verify K;
  - compare both public commitments with replay;
  - run `judgment_boundary_production_key_pins` and the key-bytes example; the eight hashes in `g8/keys.json` should not move;
  - check that the per-AIR padded heights match `3679-air-costs.tsv`.
- **B4, optional and a separate baseline step.** Replace the FxHash iteration in the table above with sorted iteration (sort `Node` / `(Id,u64)` keys). This makes traces independent of the hasher. `family_axioms.rs:130` is the only site where this changes *values*: interned set ids get renumbered. It does not change the number of sets or the heights. Keep it out of B1 so the B1 baseline compares cleanly.

## 3. C: faster interaction counting

Current cost structure, from `build_with_owned` (`witness.rs:1321-1359`):

- `collect_lookups` runs three times over every present AIR (`:1337`, `:1346`, `:1353`). Each run evaluates the AIR's whole symbolic graph on every padded row (`eval_all`), including constraint-only nodes. It allocates a `2w` row buffer and a values vector for every row (`for_each_row`, `:84-97`), and allocates and SipHashes a `Vec<F>` message for each nonzero lookup.
- `assign_multiplicities_where` (`:156`) evaluates the whole graph again on every provider AIR and clones the full trace first (`:202`).

For scale, trace construction took 2.90 / 2.86 s on generic 3679 before Phase D (README). Phase D padded main cells are 21.6 M. I have no measurement of the split between these passes. C0 says how to get it before any change.

**C0, measure first.** Time the three `collect_lookups` calls, `poseidon_trace` and `assign_multiplicities` separately inside the existing `trace_seconds`. Judge every item below against that split.

**C1, incremental recomputation (exact).** Only the three dependent tables change between passes, and on the production path they are empty in pass 1. Rows enter only through `scopes`, `unions` and `subsets`, or through the test `edit` hook.
- Keep counts per AIR: `per_air: Vec<FxHashMap<(Bus,Msg),F>>`. When an AIR's trace is replaced, recompute only that AIR's map. The total is the sum of the per-AIR maps; or keep a running total and subtract the old map before adding the new one.
- Pass 2 then evaluates only `abstraction-scope` and `axiom-union`. Pass 3 evaluates only `axiom-subset`.
- The builders still see the complete multiset, including the self-lookups of scope and subset rows. They already close those chains themselves.
- The `edit` hook can fill these tables before pass 1. Recomputing per AIR handles that case exactly. A version that assumes they are empty would not, so don't add that assumption.
- Effect: lookup evaluation drops from 3× the total cells to 1× plus the three small tables.

**C2, evaluate only the nodes interactions use (exact).** Graph nodes are topologically ordered: children have lower indices, as `eval_all` assumes. For each AIR, compute once (cached alongside the vk):
- the *count subgraph*: the nodes reachable from every `count` with `count_weight == 1`;
- the *message subgraph*: the nodes reachable from those interactions' messages.

Evaluate the count subgraph per row. Evaluate the message subgraph only if some count is nonzero. Do the same for providers in assign, using the eligible providers' message subgraph. Use one reusable `vals` buffer of full graph length, filling only the needed indices. Read `local` and `next` as slices of the matrix rather than concatenating them. This removes all per-row allocation, and constraint-only nodes such as range decompositions and hash rounds are never evaluated.

**C3, cheaper keys (exact).** Use `FxHashMap` (also B1). Store messages as `SmallVec<[F; N]>`, or intern them into a per-bus arena keyed by an Fx hash over canonical u32s. Use `entry` on a borrowed slice through `raw_entry`/`hashbrown`, so a message is allocated only on first insert.

**C4, parallelism (exact).**
- **Counting:** use rayon over (AIR, chunk of rows), each chunk building a local Fx map, and merge in a fixed tree. Field addition is exact, associative and commutative, so the merged map is identical whatever the scheduling. Any order-dependence stays confined to `messages_on_bus`, which B1 fixes by sorting.
- **Assignment:** first-provider-wins in (AIR, row) order is the meaning to keep. Do it in two phases:
  1. In parallel and read-only, evaluate every eligible provider message for each (air, row, k).
  2. Sequentially, in (air, row, k) order, look each message up in `counts` and remove it.

  Phase 2 is a cheap hash probe per provider row, and it reproduces today's assignment bit for bit.

**C5, drop the trace clone in assign (exact).** Zero the multiplicity columns. Evaluate from the live trace, collect `(row, col, count)` writes into a vector, and apply them after the loop. This equals reading from the snapshot, which is the zeroed trace, as long as no provider message depends on a multiplicity column. Assert that once per AIR from the message subgraph (C2) and fall back to the clone if it fails. This saves a full copy of every provider trace; `expression-2` alone is 10.2 M cells, about 41 MB.

**C6, fold identical padding rows (exact, guarded).**
- **Groups:** padding rows are all zero.
- **Single specs:** padding rows are `spec.witness(empty, …)`. These can be nonzero, for example `imports` padding.

Rows `n+1 … h−2` have identical `local`/`next` and `is_first = is_last = false`. Compare their bytes with memcmp instead of assuming they match. If they are identical, evaluate the counts once and add `count × (number of such rows)`. In assign, only the first identical padding row can receive a provider count, because later rows would find the message already removed. Rows `n−1`, `n`, `h−1` and the wrap-around row are evaluated normally. C2's zero-count skip already covers most padding cost, so do C6 only if C0 shows padding dominating after C2.

**Order of work and the equality oracle.** Do C1 and C5 first: small, local changes. Then C2 and C3, then C4, then C6 if justified. Keep the current `collect_lookups` / `assign_multiplicities_where` as `#[cfg(test)]` reference functions. On the replay corpus (the nine certificates in `kernel-public-values.tsv` plus the negative-suite fixtures that use `build_with`), assert:
- the count maps are equal;
- after B1, the final traces are bitwise equal between the old and new paths at `RAYON_NUM_THREADS` = 1 and 16;
- the leftover-messages diagnostics (`counts.retain`) are equal.

Soundness is unaffected by construction: this code is untrusted and only costs completeness. The negative suites must still reject in the same places, because `edit`-injected traces go through the same counting.

## 4. Join proof byte nondeterminism (pinned source)

Even with identical child proof bytes and identical inputs, two runs of `JoinKey::prove` (`crates/vlean-join/src/trace.rs:283`) can produce different bytes. There are two independent causes.

**J1, proof-of-work grinding with `find_any` (stark-backend a6b4761).**
- `vlean_spike::Engine = CpuEngine<DuplexSponge>` (`crates/vlean-spike/src/lib.rs:20`).
- `DuplexSponge`'s `FiatShamirTranscript` implementation (`transcript/duplex_sponge.rs:87`) does not override `grind`, so the trait default applies (`crates/stark-backend/src/transcript/traits.rs:72-89`): `(0..p).into_par_iter().find_any(check_witness)`. Under a multi-threaded rayon pool this returns *whichever* valid witness a thread hits first.
- The SDK's `CpuTranscript` override, which uses p3 `GrindingChallenger`, is not used here, and p3's own grinding also uses `find_any`.
- The join uses `internal_params_with_100_bits_security()`: mu PoW 20 bits, folding PoW 18 bits per WHIR round, plus the default query-phase and LogUp PoW (`stark-sdk/src/config/mod.rs:185-198`). The CPU backend grinds at `cpu-backend/src/logup_zerocheck/mod.rs:1384` and `whir.rs:62, 157, 219`.
- Each witness is serialized into the proof (`proof.rs:261, 325, 344-345`) and then observed by the transcript. So one different witness changes every later challenge and every byte that follows it.
- K (app params: mu 15, folding 5) and the link proofs have the same behaviour.

**J2, EqBits row order in the recursion verifier sub-circuit (openvm df4e8c5).**
- `generate_proving_ctxs` (called at `trace.rs:234`; the link also calls it at `vlean-link/src/lib.rs:237`) builds the EqBits AIR trace from `HashMap::<(usize,usize), …>::new()` (`crates/recursion/src/stacking/eq_bits/trace.rs:41`), using a fresh RandomState.
- Outside `cfg(all(test, feature = "cuda"))` it iterates that map unsorted (`:121-124`).
- So EqBits rows are permuted from run to run. That changes the main-trace commitment and everything after it.
- The `HashSet` in `stacking/sumcheck/trace.rs:66` only computes counts and does not affect output.

**J3, nondeterministic children (pipeline level).** K traces vary (§1), and K, link and lower join proofs vary (J1, J2). Since `KeyRow.child`, the statement roots and the recorded child transcripts all come from the child proofs, join bytes in a real run also vary through their inputs.

**Checked and not a source:**
- the join's own rows: `KeyRow`, `StatementRow`, `ItemTree` and `Requests` are appended in input order;
- `dims.sort_by_key` (`trace.rs:274`), which only feeds the budget check;
- key generation: `check_rebuild` already compares bincode bytes;
- parallel DFT, Merkle and sumcheck: exact field arithmetic with index-ordered output.

**Possible remediations. All are outside this pass's scope and are your call.**
- **J1:** a local transcript newtype in vlean-spike that delegates everything to `DuplexSponge` but grinds with `find_first`, which is deterministic: it returns the smallest index that passes. Proofs stay valid under the same verifier, keys and params, because the verifier only checks the witness. It changes the `Engine` type alias, not any pin. Expected grinding cost is similar, but measure the 20-bit mu grind.
- **J2:** after `generate_proving_ctxs` in vlean-join and vlean-link, sort the EqBits rows within each `proof_idx` segment, keeping the `is_first` row first and the padding rows last. Key the sort on `(num_bits, sub_b_value, b_lsb)`. Upstream's test-and-cuda path sorts the same map, and the AIR seems to use `next` only for the proof-index counter (`eq_bits/air.rs:81-101`). I read that part only, so confirm the AIR's constraints before relying on it. The alternative, patching openvm to always sort, would change the openvm pin.
- **J3:** follows from B1 plus J1 and J2 applied to K and the link.

Until all three are done, byte-for-byte proof comparison is not a valid equivalence test. The current practice is the right one: replayed public values, independent verification, and (after B1) trace digests.

## 5. Risks and open points

- B1 sets a new trace baseline, and the four digest pairs in the README table become historical. Record the new digests once, not a "before/after" comparison.
- C1 has to keep handling `edit`-injected rows in the dependent tables. Recomputing per AIR does this; an empty-in-pass-1 shortcut would not.
- C5 depends on provider messages never reading multiplicity columns. Assert this per AIR rather than assuming it.
- C6 must compare the padding-row bytes. Some single-spec padding rows are not zero.
- J1 and J2 are proposals only. Both touch proving-path code outside K's trace builder, and J2 depends on a constraint reading I have not finished.
