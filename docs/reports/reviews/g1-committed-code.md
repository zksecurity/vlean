# Review: judgment-boundary commits f139d6a..0cc5606 (4b2c01d, 6d5fa31, 0cc5606)

**Verdict: I found no specification soundness blocker.** I read the code only. I did not build or run anything, including the vector checker. The open items are test coverage, one hardening change and one API follow-up. None of them is a soundness bug at this commit.

## What I checked against the spec

**Hashing (`vlean-hash`) against hashing.md 4.1 and DESIGN 8.14 Encoding.** The encodings match the spec:
- tag 27 is `hash(H(27,d); open(A))`;
- tag 90 is `hash(H(90,k,kl,kr); L,R)`;
- tag 57 is `hash(H(57); F)`;
- tag 73 is `hash(H(73); empty)`;
- the axiom field is the ordinary empty AXSET digest.

`hash::judgment` accepts only kinds 1–4 with zero offsets, or kind 5 with any natural offsets. `Mode::Judgment` rejects `Member`, so no SELF can appear. Plain, BlockRelative and Normal modes reject `FVar`. `check.py` matches the Rust code.

The five vectors cover: a closed fact, a dependent open type (`y : x`), a same-level tie with different types (`y : x` and `z : Prop` at level 1), repeated `app(y,y)`, and LvlLeq with offsets 2 and 3. "Duplicate rows for the same carried type" cannot be expressed in tree vectors, so it has to be tested in refcheck. No such test exists yet.

**Open-vs-closed domain separation (`digest.rs`).** `Node::OpenExpr` and `Node::Expr` are separate cache keys. In open mode every child is visited as `OpenExpr`, so closed subtrees are traversed in open mode too and get the slot check. Closed `Expr` still rejects `Fvar`. Address computation for a slot reads only closed `Expr` nodes. Nothing writes an open digest back into the closed domain.

The `digest` structural rule, import type and value binding, and the export binding all go through `hashes.expr`. They therefore reject open terms, as 8.14 requires.

**Slot authorization (`judgment_operand`).** This matches 8.14 Binding:
- Each call runs a fresh walk over the whole operand: constants, projection owners, and carried types through `Fvar → OpenExpr(ty)`.
- It stops at `Address`, so it does not walk a declaration's own type or value. That is the address closure, as specified.
- At rank 0 (imports), an `Admitted` slot can never pass because `q < 0` is impossible. So an import needs a rank-0 declaration import, which every `Imported` slot has by `Boundary::new`.
- At rank N (exports), a slot needs either an import or `Admitted(slot)` at its role rank with `q < N`. Slot admission ranks match their rows, as the first loop of `finish` already requires.
- The walk runs for every judgment, even when no rule looked up the constant. That meets rules.md 10, "check imported facts against the rank-zero declaration basis".

**Exact provider rank (`derived_judgment`).** It requires `rank > 0` and the exact tuple `(fact, rank)`, with LvlLeq keyed by `(l, kl, r, kr)`. Rank-0 imports are inserted only by `import_judgment`, so re-exporting a rank-0 provider is impossible. `premise()` accepts rank-0 facts under the strict `<` rule, so imported judgments can be consumed.

**Mixed commitments.**
- Declaration and judgment imports share one ordered `import_fold`, and exports share one `export_tree`.
- A judgment import's cached `core` is canonicalised and compared to the recomputed core. The recomputed value, not the cached field, enters the chain.
- The rewritten legacy path is equivalent to the old one. `addresses[slot]` is `canonical(import.address)`. `info` and `axioms` are canonical-checked in `check_import`, and axiom-set digests in `Stores::new`, so `Core::digest`'s `from_u32s` cannot panic.
- Declaration and judgment cores are separated by the address and info tags (50–56/64–72 versus 57/73).

**Block exclusion.** I checked that the rule-name list covers every provider of `Fact::Admitted` for a block member: `adm-empty`, `adm-direct`/`-prop`, `adm-family`, `family-ctor`, and `finish_publication`.
- `nested-publish-*` is not in the list, but it cannot run without `adm-nested-block`. The Outer link `[0,0,0]` comes only from `nested_seal`, and the index `i` strictly increases along the chain, so without the seal row `finish_links` fails.
- Quotient admissions stay allowed, as 9.4 says.
- A block admission importing a judgment about its own type is excluded twice: by this list, and because a rank-0 import can never name an admitted slot.

**Certificate transport (14.3).**
- JSON uses the `boundary` key. Bincode uses the `MIXED_MAGIC` prefix, which cannot be a legacy fixint expression count.
- Legacy decoding uses the 5-tuple, and that matches the struct's field order.
- Mixed encodings with non-empty legacy lists are rejected on read, on write and in `validate_widths`.
- `deny_unknown_fields` and the plain serde enums reject partial or unknown J records and unknown discriminants. Trailing bytes are rejected.

**K intake guard.** `KernelCircuit::traces` is the only public way into `witness::build`, and `normalize` is private to the crate. The guard comes before `validate_widths`. `vlean-trace` always emits `boundary: None`.

**Spec arguments I re-derived.**
- `support(T) ⊆ support(e)` holds unconditionally for Check, Infer and Red. Check rules conclude with a type they synthesise, never with a caller-chosen target. The `fvb(B) ≤ d` check in check-lam and infer-lam removes every copy at level d.
- The cross-piece fvar identification is sound under rules.md 4.1. An imported fact is keyed by the exact store ids in its opening, so a local fresh variable with the same key and a different id cannot inherit it.
- A malformed carried type such as `fvar(0, Nat.succ)` makes `check-fvar` facts vacuously true, and consumers re-establish that the domain is a type.

## Findings, most severe first

1. **Native replay of judgment boundaries has no tests (coverage, high).** No refcheck test builds an `ImportEntry::Judgment` or `ExportEntry::Judgment`; the only uses are the codec round-trip and the hash tests. Untested 8.14 negatives include:
   - an import naming an admitted slot;
   - an export whose slot is admitted at `q ≥ N`;
   - a provider at the wrong rank, or a swapped kind, operand or offset;
   - `provider_rank = 0`;
   - a core mismatch;
   - non-zero offsets on kinds 1–4;
   - loose bound variables at the top level;
   - a block rule alongside a judgment;
   - an open operand at each closed-digest use;
   - duplicate fvar or type rows that should pass;
   - different levels for one exported variable.

   I understand these are being added on main.

2. **Block exclusion is a hard-coded list of rule names (hardening, medium).** The list in `boundary.rs:31-41` is complete today, but completeness rests on two indirect facts: the link-balance argument for `nested-publish-*`, and the current set of `Admitted` providers. A future block-admission rule that is left off the list would silently bypass the exclusion. The smallest robust check works on data, and it is closer to the spec's "constrained batch data shared by all relevant providers, including seals": if any judgment entry exists, reject any slot of kind Inductive, Constructor or Recursor whose role is `Admitted`. Private nested shadows and published members are such slots, while quotient slots are not.

3. **`CheckedBatch` loses the declaration/judgment discriminator (API follow-up, medium; not exploitable now).** `imports` and `exports` are bare `Core`s. 8.14 Publication needs typed occurrences carrying the kind, L, R, kl, kr and a certificate/boundary index at the 7.8 plan boundary. The strict and recomputed-base checks must reject a judgment. Today nothing native treats a `CheckedBatch` core as a declaration triple, and the strict check rebuilds from declaration-tagged openings, so a judgment core cannot be mistaken for one. G2 composition and publication will need the typed records before they consume this output.

4. **Two encodings for a declaration-only certificate (nit).** JSON `"boundary": null` and an empty `boundary {imports:[], exports:[]}` both decode. They give the same `CheckedBatch`, so this is not a soundness issue, but 14.3 says "disallow ambiguous inputs". Rejecting an empty boundary, or documenting it, would close this.

5. **The reference hasher accepts some malformed operands (nit).** `term.rs` `Expr::FVar` in judgment mode does not check that the carried type has `lbr=0` and `fvb ≤ d`, or that the top-level operand has `lbr=0`. The refcheck stores enforce these, and the vector cases satisfy them.

6. **Redundant zero-offset check (nit).** It appears both in `judgment_core`'s operand closure and in `hash::judgment`. That is harmless. Separately, the walk computes open digests for closed subtrees again instead of reusing their closed digests, which costs time only; the spec permits that reuse for nodes with checked `fvb=0`, provided the slot check still covers the whole closed subtree.

**Recommended before G2:** land finding 1, and with it the data-based exclusion from finding 2. Track finding 3 as a prerequisite for 7.8 and publication.
