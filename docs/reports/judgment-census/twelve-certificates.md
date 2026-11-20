# Cut census: can ghost judgments split oversized derivations?

All numbers are **measured** on the 12 certificates listed in Q1, unless they are marked as an estimate or as a bound.
"U" is the unsplit cost: rule rows plus the downward closure of every store node the rows mention.
Raw per-certificate data: `raw.json` (one object per certificate) in this directory.

## Method (what was actually done)

1. **Sample.** The post-reuse Init diagnostic certificates had not been kept (`target/step9/certs-after-init` does not exist), so I re-emitted 8 Init units with a copy of the existing release `vlean-coverage` binary (built 2026-11-19 15:17, after the reuse commits) through `scripts/coverage.py`. The run used the raised caps (1,048,576 live rows, 120 s, 4 GiB) and finished in 197 s with 8/8 `ok`. The 8 units are:
   - the five largest final diagnostic Init units;
   - the two largest raised-cap tail units from `step9/raised200-*`, which hit the **default** cap and replay only with the raised cap;
   - `Lean.Grind.Config.mk.injEq` (index 22756).
   The 4 largest saved Mathlib certificates came from `step9/certs-after-mathlib/`.
2. **DAG.** The certificate schema (`docs/rule-fields.json`) lists only *ranked* premises. Structural lookups (Inst, Abs, Spine, Get, LInst, …) are not described anywhere in machine-readable form. To get them I copied `crates/vlean-refcheck` into scratch and instrumented it, without changing the tracked crate. Every `Structural::premise` and every ranked-judgment lookup is logged against the row being replayed, together with the row that provided that fact (keyed by fact and rank for ranked facts). All 12 certificates replay `Ok` under the instrumented checker. There are 0 unresolved premises and 0 boundary lookups. The only self-edge is the trivial one, from the admission row.
   - Rows that no other row consumes are attached to a virtual declaration root. These are the admission row, `Digest` rows (the checker computes digests directly, so no lookup edge exists for them) and orphans. The orphans are 99.9% **exact duplicate rows** (for example 3,765 of 3,767 in 26605): a later identical provider of the same (fact, rank) is never consumed. They remain in the counts, so the root piece is slightly inflated.
3. **Exclusive size** is the size of J's dominator subtree in this DAG, computed with a binary-lifting LCA in topological order. This is exactly the set of rows that become unreachable once J is given. The **cone** is found by BFS. The **boundary** of J is the number of distinct store nodes in the downward closure of J's conclusion arguments. That closure covers expressions, the types carried by `fvar`s, levels, expression and level arrays, and slots. Axiom sets and Nat/String limbs are not counted.
4. **Aux-lemma eligibility** (theorems only): a `Check` or `Infer` row whose subject is the theorem's value v (from `adm-thm`'s `Check(v,V)` premise), or recursively a direct child of the subject of an eligible row. For `check-lam`, `check-pi`, `infer-lam` and `infer-pi` this includes the opened body `b_prime`. Same-subject steps such as `infer-check` are included too. Let bodies (`b[v]`) are excluded.
5. **Cost.** A piece's cost is its rule rows, plus the closure of the store nodes its rows mention and of the subjects it imports, plus 2 × the distinct nodes in the closure of every boundary term it exports or imports. A piece holds all terms it mentions because ids are batch-local and stores are closed downward. Both the exporter and the importer pay the hash cost. I kept the brief's cost model; it weighs a store row and a rule row equally, which understates store-heavy pieces if store AIRs are wider.
6. **Search** (greedy, not optimal):
   - Bottom-up packing on the dominator tree with a row threshold t: at a node whose residual is above t, cut its eligible dominator children, largest first.
   - Every cut set is then **costed exactly** by BFS per piece. Shared rows that are not dominated are duplicated into every piece that reaches them.
   - t is swept down geometrically (×0.8, at most 40 steps).
   - Pieces are then **packed into proofs** in dominator pre-order while the summed piece cost stays within budget. Each proof is costed exactly, and only exports that another proof imports are hashed.
   - Reported: the cheapest packed result among the cut sets whose largest piece fits.
   - The results are therefore achievable **upper bounds** on cost. A better planner could do better.
7. **Irreducible lump**: the maximum exact piece cost when every eligible cut point is cut.

## Q1. Sample

| Declaration | file | kind | rule rows | stores: expr / level / earray / larray / slot | store closure S | U |
|---|---|---|---:|---|---:|---:|
| `_private…List.MergeSort.Internal.splitRevIn…` (raised-cap tail) | init 26605 | theorem | 444,282 | 202,939 / 58 / 14,701 / 83 / 376 | 218,157 | 662,439 |
| `_private…String.Slice.Pattern…` (raised-cap tail) | init 13263 | theorem | 391,362 | 179,468 / 56 / 12,844 / 80 / 312 | 192,760 | 584,122 |
| `_private.Init.Data.Fin.Lemmas.0.Fin.coe_sub_iff_le._proof_1_3` | init 42702 | theorem | 308,563 | 142,116 / 56 / 10,314 / 78 / 312 | 152,876 | 461,439 |
| `_private.Init.Data.List.Nat.Range.0.List.find?_range'_eq_some._proof_1` | init 24562 | theorem | 266,853 | 123,731 / 57 / 8,699 / 79 / 306 | 132,872 | 399,725 |
| `Lean.Grind.Config.mk.injEq` | init 22756 | theorem | 221,112 | 152,655 / 104 / 824 / 6 / 13 | 153,602 | 374,714 |
| `Lean.Grind.Linarith.Poly.denoteN_combine` | init 40071 | theorem | 184,951 | 88,330 / 63 / 6,511 / 86 / 251 | 95,241 | 280,192 |
| `_private.Init.Data.Nat.Lemmas.0.Nat.le_or_le_of_add_eq_add_pred._proof` | init 47422 | theorem | 177,960 | 83,622 / 57 / 5,893 / 77 / 299 | 89,948 | 267,908 |
| `_private.Init.Data.String.Decode.0.ByteArray.le_size_of_utf8DecodeChar…` | init 4351 | theorem | 173,638 | 81,407 / 58 / 5,873 / 78 / 306 | 87,722 | 261,360 |
| `CategoryTheory.Abelian.mono_of_epi_of_epi_mono'` | mathlib 465450 | theorem | 117,639 | 66,906 / 130 / 2,678 / 103 / 448 | 70,265 | 187,904 |
| `CommMonCat.coyonedaType._proof_3` | mathlib 433950 | theorem | 106,536 | 51,383 / 148 / 4,612 / 187 / 172 | 56,502 | 163,038 |
| `Submodule.IsLattice.finrank_of_pi` | mathlib 661350 | theorem | 75,916 | 42,013 / 153 / 2,757 / 197 / 364 | 45,484 | 121,400 |
| `isZGroup_iff_exists_mulEquiv` | mathlib 516000 | theorem | 49,250 | 34,863 / 155 / 1,690 / 226 / 478 | 37,412 | 86,662 |

- `injEq` now has **221,112** rule rows, against the 261,853 quoted in DESIGN.md §14 q19, which predates the recorder reuse work.
- Every unit in the sample is a theorem. Every unit is also an `ok` replay, so the sample is biased toward derivations the recorder can already finish. Two units (26605 and 13263) are default-cap hits that replay under the raised cap.
- Declarations that still fail under the raised cap have no certificate and are not represented. This includes `Submodule.exists_linearEquiv_restrict_eq`, which needed more than 524k live rows and more than 180 s, and the timeouts in `final-init`. Emitting one of them was not attempted: they already failed at 120 to 180 s, and a ten-minute run gives no certificate on a cap hit.
- No definition and no inductive block is in the sample.

### Rows by family (% of rule rows)

| cert | typing | reduction | defeq | level judg. | level struct. | **Inst** | Abs | Spine | Get | Apps/Concat | Digest |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 26605 | 0.5 | 35.5 | 1.9 | 0.0 | 0.7 | **55.1** | 0.0 | 1.7 | 1.7 | 2.8 | 0.1 |
| 13263 | 0.5 | 36.1 | 1.4 | 0.0 | 0.7 | **55.2** | 0.0 | 1.7 | 1.6 | 2.8 | 0.1 |
| 42702 | 0.5 | 35.4 | 1.5 | 0.0 | 0.8 | **55.3** | 0.0 | 1.7 | 1.6 | 2.8 | 0.1 |
| 24562 | 0.6 | 35.0 | 1.5 | 0.0 | 1.0 | **55.6** | 0.0 | 1.7 | 1.6 | 2.7 | 0.2 |
| 22756 injEq | 1.8 | 0.0 | 0.1 | 0.0 | 0.0 | **88.9** | 8.9 | 0.0 | 0.2 | 0.0 | 0.0 |
| 40071 | 1.5 | 22.5 | 0.7 | 0.0 | 1.9 | **66.0** | 1.5 | 1.6 | 1.9 | 2.2 | 0.2 |
| 47422 | 0.5 | 33.3 | 1.4 | 0.0 | 1.5 | **56.7** | 0.1 | 1.7 | 1.7 | 2.8 | 0.2 |
| 4351 | 0.5 | 33.4 | 1.3 | 0.0 | 1.5 | **56.6** | 0.1 | 1.8 | 1.7 | 2.8 | 0.2 |
| 465450 | 1.1 | 17.8 | 2.4 | 0.1 | 4.3 | **68.4** | 1.6 | 1.1 | 1.5 | 1.4 | 0.4 |
| 433950 | 1.2 | 18.3 | 4.5 | 0.1 | 2.7 | **65.4** | 0.9 | 2.5 | 3.9 | 0.2 | 0.2 |
| 661350 | 1.3 | 22.6 | 5.1 | 0.1 | 6.9 | **55.7** | 2.5 | 1.9 | 3.2 | 0.1 | 0.5 |
| 516000 | 2.8 | 10.2 | 3.0 | 0.2 | 11.5 | **63.9** | 1.8 | 2.2 | 2.9 | 0.3 | 1.0 |
| pooled | 0.8 | 28.7 | 1.7 | 0.0 | 1.5 | **60.4** | 1.2 | 1.6 | 1.7 | 2.2 | 0.2 |

"reduction" includes the `nat-*` literal helpers. Admission rows: 1 to 34 per certificate. These are `adm-thm` plus helper rows that my prefix classifier puts in the admission family. None belongs to an inductive block, since every unit is a theorem.

## Q2. Judgment cones, exclusive sizes and boundaries

Columns:
- **J rows**: judgment rows.
- **aux-elig.**: aux-lemma-eligible rows.
- **# J with excl ≥ N/2, N/4, N/8, N/16, N/32**: how many judgments dominate that much. The aux-eligible subset is in brackets.
- **Top J**: the judgment with the largest exclusive size.
- **bnd/excl p10/p50/p90**: boundary nodes divided by exclusive rows, over judgments with exclusive size ≥ 1% of N.

| cert | J rows | aux-elig. | # J with excl ≥ N/2,4,8,16,32 (aux) | top J: kind/rule, excl / cone, boundary, cone store, fvars | bnd/excl p10/p50/p90 |
|---|---:|---:|---|---|---|
| 26605 | 167,728 | 1,980 | 5,10,17,31,39 (all aux) | Check/check-lam (the value), 81.5% / 99.0%, 2,161, 217,629, closed | 0.013 / 0.038 / 0.057 |
| 13263 | 148,140 | 1,807 | 6,11,26,52,101 (6,11,26,52,65) | value, 87.6% / 99.0%, 2,027, 192,446, closed | 0.013 / 0.032 / 0.056 |
| 42702 | 115,264 | 1,621 | 6,11,22,40,57 (all aux) | value, 86.7% / 99.0%, 2,127, 152,579, closed | 0.020 / 0.035 / 0.063 |
| 24562 | 98,801 | 1,557 | 9,11,25,34,54 (all aux) | value, 85.9% / 98.9%, 1,725, 132,582, closed | 0.021 / 0.038 / 0.094 |
| injEq | 4,302 | 3,522 | 37,76,91,127,207 (37,76,91,103,152) | value, 90.6% / 90.7%, 3,776, 143,282, closed | 0.031 / 0.108 / 0.225 |
| 40071 | 45,489 | 1,144 | 9,85,171,226,324 (9,18,104,139,149) | value, 97.1% / 99.2%, 2,874, 94,730, closed | 0.014 / 0.063 / 0.174 |
| 47422 | 62,534 | 897 | 7,7,11,22,183 (7,7,11,22,36) | value, 92.8% / 98.9%, 1,008, 89,671, closed | 0.025 / 0.063 / 0.131 |
| 4351 | 60,990 | 823 | 8,15,17,38,161 (8,15,17,27,32) | value, 96.8% / 98.9%, 942, 87,435, closed | 0.023 / 0.064 / 0.140 |
| 465450 | 24,832 | 545 | 7,13,19,36,131 (7,12,13,18,19) | value, 55.0% / 86.5%, 1,368, 58,302, closed | 0.063 / 0.182 / 0.414 |
| 433950 | 25,317 | 454 | 4,11,11,46,183 (4,4,4,13,35) | value, 52.0% / 64.2%, 442, 36,816, closed | 0.034 / 0.057 / 0.245 |
| 661350 | 22,006 | 450 | 0,21,22,92,97 (0,10,10,12,15) | Check/check-pi of the **type**, 36.0% / 47.1%, 545, 22,229, closed, not aux | 0.012 / 0.150 / 0.216 |
| 516000 | 7,765 | 502 | 4,8,24,37,84 (4,8,21,30,39) | value, 65.9% / 84.6%, 1,749, 27,788, closed | 0.050 / 0.129 / 0.322 |

- The largest non-aux judgments are much smaller: `DefEq/defeq-app` with exclusive 1.9 to 6.5% in the large Init units, and in Mathlib a `check-app` with 20 to 27% that is open, with 6 to 11 fvars.
- The top 60 judgments per certificate, with cone, exclusive size, boundary, cone store, fvar count and aux flag, are in `raw.json` under `top_candidates`.

**Observations:**
- **Boundaries are small and cones are big.** A large judgment's boundary is typically 1 to 15% of its exclusive rows. The proof term itself is only 1k to 4k nodes. The 90k to 200k store nodes are intermediate terms created *inside* the derivation (reducts and instantiation results).
- The cone of every big J is store-heavy: its cone store is 40 to 65% of its cone rows.
- **The large-exclusive judgments are mostly on the value's typing spine, and so are aux-lemma-eligible.** The exception is 661350, where the biggest single lump is the typing of the **statement**, which cannot become a lemma.

## Q3. Cuttability

Each cell is: proofs / largest proof ÷ U / ghost judgments exported (open ones) / total cost ÷ U (overhead factor) / share of the overhead due to re-interning stores plus boundary hashing. "no (x)" means no cut set the greedy found fits; x is the best largest piece it found, ÷ U.

### (i) Aux-lemma cuts only (Check or Infer on sub-terms of a theorem's value)

| cert | budget U/2 | U/4 | U/8 |
|---|---|---|---|
| 26605 | 10 / 0.31 / 330 (159) / 2.66 / 37% | 21 / 0.21 / 349 (175) / 3.46 / 38% | no (0.20) |
| 13263 | 4 / 0.43 / 3 (3) / 1.65 / 37% | 17 / 0.22 / 275 (145) / 2.66 / 39% | no (0.14) |
| 42702 | 7 / 0.49 / 201 (82) / 2.21 / 38% | 22 / 0.25 / 289 (150) / 3.58 / 39% | no (0.15) |
| 24562 | 8 / 0.38 / 198 (93) / 2.39 / 38% | 19 / 0.24 / 282 (142) / 3.25 / 39% | no (0.16) |
| injEq | 3 / 0.47 / 2 (2) / 1.13 / 80% | 7 / 0.23 / 6 (5) / 1.31 / 88% | 29 / 0.12 / 38 (27) / 2.14 / 96% |
| 40071 | 3 / 0.45 / 2 (2) / 1.29 / 51% | no (0.41) | no (0.41) |
| 47422 | 7 / 0.39 / 119 (44) / 2.14 / 39% | 19 / 0.22 / 147 (65) / 2.91 / 42% | no (0.21) |
| 4351 | 6 / 0.49 / 104 (37) / 1.96 / 40% | no (0.27) | no (0.27) |
| 465450 | no (0.62) | no | no |
| 433950 | 3 / 0.50 / 34 (2) / 1.19 / 57% | no (0.50) | no (0.50) |
| 661350 | no (0.71) | no | no |
| 516000 | 6 / 0.49 / 8 (7) / 1.92 / 57% | no (0.49) | no (0.49) |

**Fits: 10 of 12 at U/2, 6 of 12 at U/4, 1 of 12 at U/8.**

### (ii) All five judgment kinds

| cert | U/2 | U/4 | U/8 |
|---|---|---|---|
| 26605 | 13 / 0.29 / 8,381 (1,362) / 1.67 / 82% | 25 / 0.19 / 8,542 (1,417) / 1.96 / 80% | 51 / 0.11 / 8,547 (1,410) / 2.34 / 79% |
| 13263 | 7 / 0.32 / 688 (35) / 1.58 / 58% | 20 / 0.18 / 5,296 (804) / 1.92 / 71% | 43 / 0.10 / 5,380 (814) / 2.33 / 72% |
| 42702 | 7 / 0.32 / 618 (166) / 1.62 / 60% | 22 / 0.18 / 4,849 (835) / 2.03 / 80% | 48 / 0.12 / 4,919 (844) / 2.48 / 80% |
| 24562 | 10 / 0.29 / 3,376 (340) / 1.65 / 73% | 20 / 0.18 / 3,429 (352) / 2.00 / 73% | 41 / 0.11 / 3,426 (362) / 2.45 / 73% |
| injEq | 3 / 0.47 / 2 (2) / 1.13 / 80% | 8 / 0.21 / 7 (7) / 1.31 / 88% | 30 / 0.12 / 29 (28) / 2.14 / 96% |
| 40071 | 4 / 0.41 / 3 (3) / 1.29 / 50% | 10 / 0.24 / 9 (9) / 1.75 / 48% | 34 / 0.11 / 803 (381) / 2.33 / 75% |
| 47422 | 7 / 0.40 / 189 (62) / 1.55 / 55% | 14 / 0.22 / 377 (119) / 1.95 / 61% | 42 / 0.12 / 1,904 (529) / 2.35 / 81% |
| 4351 | 6 / 0.39 / 96 (29) / 1.57 / 50% | 12 / 0.25 / 113 (36) / 1.95 / 52% | 45 / 0.12 / 2,499 (548) / 2.54 / 82% |
| 465450 | 8 / 0.41 / 495 (335) / 1.64 / 82% | 26 / 0.23 / 1,285 (715) / 2.33 / 84% | 64 / 0.12 / 1,351 (753) / 3.39 / 87% |
| 433950 | 4 / 0.42 / 9 (7) / 1.13 / 67% | 8 / 0.24 / 11 (9) / 1.32 / 60% | 18 / 0.12 / 41 (36) / 1.63 / 70% |
| 661350 | 5 / 0.49 / 290 (220) / 1.30 / 87% | 9 / 0.23 / 106 (85) / 1.46 / 76% | 32 / 0.12 / 788 (669) / 1.95 / 83% |
| 516000 | 4 / 0.46 / 6 (6) / 1.55 / 59% | 17 / 0.22 / 293 (240) / 2.09 / 85% | no (0.22) |

**Fits: 12 of 12 at U/2 and U/4, 11 of 12 at U/8.** Overhead factor, as median (range):
- U/2: 1.56 (1.13 to 1.67)
- U/4: 1.95 (1.31 to 2.33)
- U/8: 2.34 (1.63 to 3.39)

### (iii) Judgments plus `Inst` facts (boundary = source, substitution array, result)

This is practically the same as (ii). At U/4 and U/8 the overhead is within ±0.1 of (ii), except 465450 at U/8 (3.66 against 3.39) and 516000 at U/4 (2.34 against 2.09), which are worse. 516000 still does not fit U/8. The full table is in `summary.txt` under "Q3 packed / judgments_inst". With this greedy, adding Inst cut points **does not help**: the Inst chains are not where the budget binds (see Q4), and each Inst boundary drags in two full terms.

**Overhead decomposition.** Under (ii):
- Re-interning stores (Σ store over proofs ÷ S): 1.07 to 1.59× at U/2, 1.18 to 2.16× at U/4, 1.70 to 3.05× at U/8.
- Boundary hashing: 0.03 to 0.36 U at U/2, 0.05 to 0.68 U at U/4, 0.18 to 1.32 U at U/8.
- Duplicated rule rows (rows shared by several pieces): Σ rows over proofs is 1.04 to 1.43× N at U/2, 1.06 to 1.68× N at U/4 and 1.07 to 1.58× N at U/8.

Store re-interning plus hashing are 50 to 96% of the overhead. Ghost counts in the thousands are an artifact of the greedy: it cuts many tiny siblings. Even so, the export hashing is counted only for ghosts some other proof actually imports.

## Q4. What cannot be cut

These are the maximum exact piece costs when every eligible point is cut. Under aux-only cuts the irreducible lump is large:

| cert | aux-only: lump (cost ÷ U, what) | judgments: lump (cost ÷ U, what) | judgments + Inst |
|---|---|---|---|
| 26605 | 0.20, declaration root: reductions and Inst under non-spine premises of the top `check-app` rows | 0.029, root: 1,287 rows, 9,477 store, 4,139 hash nodes | 0.029 |
| 13263 | 0.14, root | 0.027, root | 0.027 |
| 42702 | 0.15, root | 0.034, root | 0.034 |
| 24562 | 0.16, root | 0.035, root | 0.035 |
| injEq | 0.11, root | 0.066, one `check-lam`: 3,527 Inst rows of one 3,329-deep `inst-lam` chain, plus a 3,776-node subject | 0.056, the same `check-lam`: 304 Abs rows, store 6,908, hash 6,908 |
| 40071 | 0.41, one `check-let` (73,604 rows: Inst 34k, reduction 16k) | 0.057, `check-lam` with a 2,874-node subject | 0.054, root |
| 47422 | 0.21, a `check-app` (35,754 rows) | 0.038, root | 0.038 |
| 4351 | 0.27, a `check-app` (45,297 rows) | 0.038, root | 0.038 |
| 465450 | 0.62, a `check-let` (70,726 rows) | 0.103, root (798 rows, 13,751 store) | 0.103 |
| 433950 | 0.50, root (the **statement's** typing: `check-pi` chain) | 0.055, root | 0.055 |
| 661350 | 0.71, root (statement typing, 49,918 rows) | 0.124, root (980 rows, 9,774 store) | 0.124 |
| 516000 | 0.49, root | **0.225**, root (940 rows, 14,072 store, 2,240 hash nodes) | 0.225 |

- **Under judgment cuts nothing big is irreducible in rows.** The largest piece by rows is 0.3 to 4.4% of N. What remains is the **declaration root piece**: the admission, digests of the type and constants, level work, and the duplicate orphan rows. Its cost is the **store**: the declared type, the value and the imported subjects, which it must intern and hash. It is 3 to 12% of U on most units and 22.5% on 516000. To go below that, the declaration's own type and value terms would have to become exportable, or the root piece must not hold the whole value (it already imports `Check(v,V)`, but must intern v and hash it).
- **injEq** is the only unit where a single judgment is the lump: one `check-lam` whose instantiation chain is 3.3k deep. Cutting at Inst facts reduces its rows to 304, but the boundary of about 3.8k nodes, paid twice, remains. Exporting `Inst` facts therefore does not remove it; only a smaller boundary representation would.
- **Under aux-only cuts** the lumps are 11 to 71% of U and have two sources:
  - Non-spine premises of spine rows: the `Red`/`DefEq` chains plus their Inst work under a `check-app` or `check-let`. Exporting them needs `Red`/`DefEq` ghosts.
  - On Mathlib, the typing of the theorem **statement** (`Check(t,S)` in `adm-thm`). No lemma can remove it; only a ghost `Check` on the type can.
- **Inductive blocks:** no rows of an inductive block's admission occur in the sample, which has no inductive unit. Whether stage rows that mention the block's own types could be split is **not measured**.

## Conclusion

1. **Does it work?** On this sample, yes: with all five judgment kinds exportable, every certificate splits into proofs of at most U/4, and 11 of 12 into proofs of at most U/8. The overhead is substantial and grows with the split:
   - total work 1.13 to 1.67× U at U/2;
   - 1.31 to 2.33× U at U/4;
   - 1.63 to 3.39× U at U/8.
   These come from a greedy planner, so they are upper bounds.
   Whether that is "acceptable" depends on what the budget buys. If the binding constraint is per-proof memory, as for `injEq`'s 13.3 GiB, a 2 to 2.5× total cost for a 4 to 8× smaller peak is plausibly acceptable. If the constraint is total proving time, it is not free.
2. **Where the work sits.**
   - About 60% of rows are `Inst` and about 29% reduction (mostly in Init). Typing rows are under 3%.
   - The work is concentrated under the value's typing spine: one judgment, the whole value, dominates 52 to 97%, and a handful of nested spine judgments split it naturally. It does not sit in a few giant isolated reductions or equalities: the largest non-spine judgments dominate 2 to 7% of rows in Init and 20 to 36% in Mathlib (two of the four Mathlib maxima are the typing of the statement).
   - Terms are cheap at the boundary, at 1 to 15% of a cone, but expensive inside: every cone's store is 40 to 65% of its rows. That is why re-interning stores, not hashing, is the main overhead at coarse splits. Hashing takes over at fine splits.
3. **Auxiliary lemmas alone** get 10 of 12 under U/2, 6 of 12 under U/4 and 1 of 12 under U/8, at a higher overhead than ghosts at the same budget (2 to 3.6×). The cause is that the lump under a spine row includes its `Red`/`DefEq` premises, which a lemma cannot cut. On Mathlib, the root piece that remains under lemma cuts, mostly the typing of the statement, is 34 to 66% of rows for 661350, 433950 and 516000. Lemmas cannot remove it. The cheap mechanism therefore covers the first factor of 2 for most Init units and for `injEq` (which goes to U/8 with lemmas alone: its derivation is pure typing and instantiation). It does not cover Mathlib statements or finer budgets.
4. **Exporting `Inst` facts adds nothing measurable** with this planner.

## What the sample does NOT tell us

- **Survivor bias.** Only declarations the recorder already finishes are represented. Mathlib units that still hit the raised cap or time out (for example `Submodule.exists_linearEquiv_restrict_eq`) may have different shapes: one giant `DefEq`, say, which is exactly the case ghosts are meant for. The caps stop the recorder before any certificate exists.
- **Definitions and inductive blocks** are absent. For a definition no aux-lemma path exists, and all splits need ghosts. Inductive-admission splitting is not measured.
- **The cost model** counts a store row like a rule row and a hash at 2 rows per node. Real AIR widths and the padded power-of-two heights at the 2^19 stacked-height limit are not modelled, so "U/4" is a row count, not memory. The relation to 13.3 GiB is not established here.
- **The planner** is greedy (dominator-tree packing, one bin pass). The numbers are achievable upper bounds, not optima. The bound is also inflated where the root piece keeps dead duplicate rows (up to 3.8k rows).
- **Fixed recorder.** A different recorder strategy (the rule change in §11.17 that discharges `inst-skip` lookups directly, or less re-instantiation) would change the Inst share and therefore everything above.
- **Not modelled:** the ghost-leaf tree and accumulator cost, the soundness argument, and the rank discipline for imported judgments.

## Where the brief turned out to be wrong or incomplete

- **Premises cannot be resolved from the certificate plus the schema alone.** `docs/rule-fields.json` lists only rank-bearing premises. Structural premises (Inst, Abs, Spine, Get, LInst, Occurs, …) are defined only in the reference checker's code and in the prose of `docs/rules.md`. I resolved them by instrumenting a scratch copy of `vlean-refcheck`.
- **Ranked premises resolve uniquely** by (fact, premise rank). A certificate can contain several identical providers; only the first is consumed and the others are dead rows (about 1% of rows).
- **`Digest` rows are not consumed through lookups** in the reference checker, which hashes directly. They are attached to the declaration root here.
- **`injEq`'s size has changed** since §14 q19 was written: 261,853 → 221,112 rows after the reuse work. It is a theorem whose derivation is 89% `Inst` and 9% `Abs`, with almost no reduction.

## Reproduce

```sh
S=/tmp/claude-0/-root-vlean/ea2d1f9f-9dab-4072-9953-d3722d3f18b0/scratchpad/cut-census
# 1. emit the 8 Init certificates (197 s, 1.6 GB peak). Run from $S: the socket path must be short.
cd $S && echo '[22756, 26605, 13263, 42702, 24562, 40071, 47422, 4351]' > init-indices.json
cp /root/vlean/target/release/vlean-coverage $S/vlean-coverage.bin   # build of 2026-11-19 15:17
VLEAN_COVERAGE_BINARY=$S/vlean-coverage.bin python3 /root/vlean/scripts/coverage.py \
  /root/vlean-ext/exports/init.ndjson e1 --jobs 2 --working-set-mib 8192 --indices init-indices.json \
  --max-rows 1048576 --seconds 120 --private-mib 4096 --keep certs-init
# 2. build the instrumented checker and the analysis (crate in $S/rc, deps by path, Cargo.lock copied, toolchain 1.100.0)
cd $S/rc && CARGO_TARGET_DIR=/root/vlean/target cargo build --release --offline -j 6 && cp /root/vlean/target/release/cut-census $S/cut-census.bin
# 3. run (about 36 s for all 12, 3 in parallel, 0.74 GB max RSS each)
cd $S && M=/root/vlean/target/step9/certs-after-mathlib
ls certs-init/*.bin $M/465450.bin $M/433950.bin $M/661350.bin $M/516000.bin | xargs -P 3 -n 1 sh -c \
  './cut-census.bin meta.json "$0" > "res-$(basename $0 .bin).json" 2> "res-$(basename $0 .bin).err"'
python3 summarize.py > summary.txt     # tables; also writes raw.json
```

- `meta.json` maps unit index to name and kind. It was built from `step9/final-init`, `step9/final-mathlib`, `step9/raised200-*`, `coverage-v9-rest` and `e1/units.ndjson`.
- The instrumentation is in `rc/src/lib.rs` (`mod trace`) and in perl substitutions at `judgments.insert/contains`, `Structural::insert` and `Structural::premise`. The analysis is `rc/bin/cut_census.rs`.
- The build left one untracked binary, `/root/vlean/target/release/cut-census`, in `target/`.
