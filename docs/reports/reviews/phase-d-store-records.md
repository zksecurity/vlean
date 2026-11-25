# Review of change 3: reusing store records within each rule (9cb0c6b)

I found no soundness, completeness or witness defects. I did not run any builds, tests, proofs or keygen, so every count below was checked by arithmetic against the diff, not by measurement.

**Scope:** commit 9cb0c6b, compared with its parent ed75903 and with the spec in 9f9a3a9 (DESIGN.md "Phase D proposal for repeated store records…" and §4 of the gadget-specification review).

## 1. What changed

- `Spec::record` (`crates/vlean-circuit/src/air.rs:527`) now caches records per rule. It does this only for `Expr | Level | ExprArray | LevelArray | Slot | AxiomSet`, and only while `record_cache` is `Some`.
- The cache key is `(bus, id.normalized(), gate.clone(), N)`. On a hit, `record` returns `Local(first + i)` and emits no lookup and no boolean constraint for the count.
- The cache is turned on only by `Spec::new_rule` in `rule::build` (`rule.rs:32`). `finish_rule` at `rule.rs:86` clears it.
- Stores, hash AIRs, `abstraction_scope_air`, `admission_spans`, the import-opening AIRs and every other `Spec::new` caller do not cache.

## 2. The six stores and their providers

| Check | Result |
|---|---|
| Providers of the six buses | Each uses `provide` with a free `Column::Mult`, guarded only by `(1-active)·mult = 0`: Expr `store.rs:244`, Level `:314`, both arrays via `array_air`, Slot `:400`, AxiomSet `axiom.rs:46`. None uses `provide_once` or `FixedProvider`, so adding to a provider's multiplicity is always allowed. |
| Uniqueness of the payload per live id | Not needed for soundness. It matters only for projecting an arbitrary old witness (see §3). This matches the spec review's argument. |
| `ExprHash` and other buses | Not cached. The test pins this (two `ExprHash` records stay distinct). |

## 3. Soundness: projection and extension

- **New ⇒ old (soundness).** This holds without conditions. Copy the merged payload into the second set of columns. Every old constraint on that copy then becomes a constraint the new circuit already enforces. The restored lookup sends the same tuple with the same gate, so whenever the gate is non-zero the provider row already exists, and its `Mult` can be raised by the gate value. The boolean check on the gate is the same constraint as before. Nothing here depends on how payload uses are gated.
- **Old ⇒ new (projection).** This direction needs the gate-scoping condition, and DESIGN now says so ("Projection on inactive rows needs… The reverse extension always works"), as the spec review asked. In the honest case the condition never comes into play, because `Spec::witness` fills `Column::Record(bus, id, i)` from `records[(bus, eval(id))]` (`air.rs:804`). Two ids that normalize equal therefore evaluate equal on every row.
- **Id normalization.** It sums coefficients per `Cell` (Local, Next or Public plus index), drops zero coefficients, and keeps the offset. `Hash` and `Eq` are derived on `Cell` and `E`, and BabyBear's `Hash` agrees with its `Eq`. This is the identity the spec asks for.
- **Gates.** They are compared structurally (the derived `PartialEq` compares the term vectors in order), which can only miss merges, never add them. The test pins `g + 0 + other - other` as a different gate.
- **Columns.** The first payload's columns are contiguous: `entry.insert(self.columns.len())` is followed directly by N calls to `push`, with nothing in between. Width N is part of the key, and `Records` stores one fixed width per bus.
- **The id kept in the column.** `Column::Record` and the lookup message keep the first caller's raw id. A later caller's id may be written differently, but it evaluates to the same value.

## 4. Optional, padding and gated uses

- In `rule::build` every schema field is recorded under `g = valid`. The helpers `ea`, `la` and `expression`/`level` (`store.rs:110`) use `self.g` or a gate passed in, and nothing reassigns `Rule.g`. So almost all merges happen under `valid`.
- Records under sub-gates merge only with records that have a structurally equal gate.
- **Padding:** with `valid = 0` all counts are zero. The silent witness is unchanged apart from fewer columns.
- **Optional premises and judgment lookups:** these use other buses and are untouched.

## 5. Group guards

- The cache is cleared before group construction. Members are built from their own Specs, so each surviving slot still belongs to exactly one member (row 49).
- `check_multiplicity_guard` and `check_padding` are unaffected: the merging removes only consumer lookups and their boolean constraints, never a provider `Mult`.
- Record columns stay row-local (`group.rs:185`).

**The inventory changes add up.** Every removed lookup takes away exactly one interaction and one boolean constraint for its count:

| Member set | Per-member change (constraints, interactions) | Total interactions removed | Key interactions |
|---|---|---|---|
| Quotient members | (67,26)→(65,24) ×4; (110,69)→(99,58); (108,68)→(97,57) | 30 | 285→255 ✓ |
| String members | −2, −2, −1, −3, −4, −12 (paired) | 24 | 237→213 ✓ |

The constraint total of 556 is unchanged in the key, which is consistent with keygen deduplicating identical constraints. The shifted failure indices in `quotient.rs:458` (45→41 and 34→32) also fit removed constraints that come before the failing one.

## 6. The rule oracle (`tests/groups/quotient_string.rs`)

- The oracle caches by `(bus, id value)`, not by the id's structure. That is fine for the fixed pseudo-random rows: ids that differ structurally collide with negligible probability, and any mismatch in merging would show up as a full message-sequence mismatch.
- Every oracle `record` uses `need` under the member's selector, which matches the circuit's `&g`.
- Excluding `import-opening-*` is correct: those AIRs come from `boundary.rs:54` through `Spec::new` and do not cache.
- **Weak spot:** because it merges by value and ignores the gate, the oracle copies the circuit's rule rather than checking it independently. If the circuit wrongly merged across different gates, this oracle would not catch it. The structural unit test (§7) does cover that case.

## 7. Negative tests and pins

- **`rule_store_records_require_same_id_bus_gate_and_width`** covers:
  - an id whose terms cancel (merged);
  - a different id;
  - a different gate, and a gate that differs only in structure;
  - a different bus;
  - a different width on the same bus;
  - a bus that is not cached.

  It also asserts that the width does not grow on a hit.
- **`beta_record_rejects_mutations_to_each_authenticated_field`** mutates every message field of the first Expr and ExprArray interaction of `red-beta` and expects the bus to be unbalanced. It correctly uses the column indices from the verifying key's DAG, which works whether or not the rule is grouped.
- **Probe file:** only `group-admission` and `group-nested-seal` change, which matches DESIGN.

## Nits (none blocking)

1. **Unit test gaps.** The test does not show that ids differing only in offset (`id` against `id + 1`), or only in the cell tag (`Local(k)`, `Next(k)`, `Public(k)`), stay distinct. Two more assertions would pin those parts of the key.
2. **Beta test reach.** It mutates only the *first* interaction on each bus. It does not show that the payload of a merged second read is the same authenticated column; that is only implied by the inventory pins. Asserting that `red-beta` has exactly one interaction per merged (bus, id) would make it explicit.
3. **Figures only in DESIGN.** The per-rule counts (inst-app 66/12, red-app 55/13, red-beta 75/14) and the key totals (22,560 columns, 9,232 slots, 10,299 constraints) appear only in DESIGN.md, and I could not check them without running. The column drop since §11.10's "27,561 at this stage" is large (about 5,000 columns, about 1,150 slots); someone should confirm it with a measured run.
4. **History wording in DESIGN.** The added paragraph is written as a change log ("move from 88/15… to…", "changes from 10,312 to 10,299"). The project keeps DESIGN.md lean and without history; stating only the current figures would follow that.
5. **Wording of the code comment.** At `air.rs:529`, "Only these stores enforce a unique full payload for every live id" gives uniqueness as the reason for the whitelist. Uniqueness is needed only for projecting an old witness, not for soundness. Something like "projection needs unique payloads; extension needs only a free provider Mult" would say what the whitelist actually protects.

**Verdict:** approve.
