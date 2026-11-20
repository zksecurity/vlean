# Independent review record: B0: specification of sections 7, 10.10 and 10.11

Reviewer: Claude Opus 5.5, started by the coordinator as a separate read-only agent with no access to the worker's conclusions. Commit reviewed: `507786b`. Date: 2026-11-19 to 2026-11-20. The text below is the reviewer's report, unedited. File and line references are to the reviewed commit.

---

I found nothing that blocks implementation. B0 is done as specified: the rules in 7.3 are unchanged, the column-level specification enforces every 10.9 requirement I tested, and all stated totals reproduce. Line numbers below refer to `<frozen checkout>/DESIGN_507786b.md`. Three points need the user's attention (A1, A2, A3), and five should be fixed but do not block.

## A. Scope

- `git diff --stat a9e8a16..507786b` touches only `DESIGN.md`, `ROADMAP.md` and `docs/hashing.md`. All are documentation.
- Section 7.3 (L487–519) is byte-identical between the two commits.
- In the decision log, the only change to an existing row is the "superseded …" marker on row 31. Rows 75, 76 and 77 are new; 76 is labelled "Drafting choice by the B0 worker … not reviewed by the user". No other row whose "Decided by" starts with "User" changed.

For the user to confirm (not defects):

- **A1.** Row 75 quotes the user as "Use Poseidon in sponge mode for hashing" but applies it only to the accumulator node ("K retains its existing boundary"). Question 21 (L6183) still lists "Whether object hashes and K's boundary also move to sponge mode" as open. Section 7.1 (L443) also reads the output from the half that is carried between calls, not the overwritten half, which is plain compression chaining rather than a textbook sponge. **Fix:** confirm with the user that P(P(H(83),l),r) for the node only is what they meant.
- **A2.** Row 77, the computational reading that sections 5.2 and 7.2 now rest on, is still "pending user confirmation". The restated soundness claim is therefore conditional on that decision.
- **A3.** `ROADMAP.md` replaces the "On hold" note with "Phase B started on 2026-11-19 on the user's go-ahead". The repository cannot show whether the user gave that go-ahead.

## B. Soundness of the specification

I found no violating witness for Link (append and fill), Replace (two children, one child, empty path) or Rearrange (including `E` items).

1. **Roots from verified children, and arity.** The statement row J1 receives `(0,1,j)` on v and `(1,1,j)` only on t, and demands consistency `(1,0,1)` only on t (L3851–3853).
   - A second verified child in mode u or a leaves that child's AIR 1 public values unreceived, so the bus does not balance.
   - Mode t with one child has no provider for its index-1 receives.
   - V=A0 holds on t+a. Rearrange's target T is B0, which comes from the child.
2. **Double path.** One row carries one rank r and the shared `dir` and `G` columns for both folds (L3670–3673), so the folds cannot use different siblings or directions.
3. **Chains on the path and item buses.**
   - Ranks: on step rows byte(r−1) forces r into 1…256, and done rows force r=0, with no field wrap.
   - Export tree: m<n≤2m with 0≤e≤23 holds over the integers, and n<2^24.
   - Item tree: child sizes are at least 1 and their sum is at most 2^25.
   - Every demand comes from one statement row (L1, J1; first v=1, then next.v=0) or from a strictly larger row. Any matching therefore forms a tree rooted at that row, with no cycles, detached rows or shared provisions.
   - The import stream L42 is a contiguous item…end prefix (next.live=item, last item=0), and its single end row is matched to L1's End demand.
4. **Imports.** The same column C feeds `B=P(A,C)` and `Lf=P(H(82),C)`, and each item row sends Path exactly once.
5. **Exports.**
   - Singleton: L44 gives `Kx=P(H(81),q)`, `X=P(H(82),Kx)`, so the outer `CORE` compression is opened.
   - n=0: Kx is forced to K's empty constant and X=E.
   - n=1 can only be provided by L44, and n=0 has no provider at all.
6. **Rearrange items.** Leaves are either empty (with X=E) or open (sending Path). Kinds are disjoint, so an item cannot be neither.
7. **Unconstrained columns feeding messages.** Every free column (the rank `k`, `Dg` in fill form, `i` on terminal rows) is either bounded by its provider or fixed by the matching send.
8. **Padding rows.** Every interaction count is a kind flag or a sum of kind flags. `b(1−v)=append(1−v)=0` keeps L1's padding silent.
9. **Node formula.** I checked L1 append, L43, L45, L46/join42 and join44. Each computes the first call M=P(H(83),lft) as a looked-up column and feeds that same M into O=P(M,rgt), with lft/rgt chosen by `dir` before absorption. Leaves use H(82), and E is P(H(84),Z).
10. **Profile table in join AIR 0.**
    - In J0 (l=v), the boolean h forces j=u=h=0, so the child flag and depth are 0.
    - In J (l=0), a flag-0 child would force h=1 and fails.
    - Copy/zero rows match the 10.7 table.
    - The cache selector `l·c.K + j·c.L + u·c.J0 + h·c.J` matches what each child's AIR 3 actually encodes.
    - A cache half introduced at one level is checked by the parent or by the native root.
    - Mixed depths 1 and 2 give depthOut=2 in either order.

    I found no wrong cache or pre-hash that would be accepted.

## C. Completeness for an implementer

**Should fix (does not block):**

- **C1. Bus indices are ambiguous** (L3611–3612): "starting at sub.next_bus_idx()+1 in the order End, Path, Tree, Double, Item … Keys only register the interactions they use." It does not say whether a join numbers Double +4 and Item +5 (fixed slots) or renumbers the buses it uses from +1. "Consistency at +0" also needs to say it is the stock PvsAirConsistencyBus. **Fix:** give absolute offsets per key, e.g. Double=+4 and Item=+5 in J0 and J.
- **C2. Gating on L44/L45 is unstated** (L3655–3658): "On boolean v … Require U(gap)=n−m−1 and U(slack)=2m−n." The constraint count of 3 fits either reading. Ungated, the all-zero padding that trace generation produces fails, since 0 = −1. **Fix:** write "on v require …".
- **C3. Trace-generation inputs have no type.** L3685–3699 says what rows to emit but not the witness record they come from: anchor d, form bit, siblings and directions, per-import paths, join mode, item tree with per-item paths. Appendix E leaves only the manifest *file* format open. **Fix:** define the in-memory link and join witness types, or add them to Appendix E for B1/B2.
- **C4. Stale estimates in 10.9** (L3550–3555): "about 1,940 columns … about 1,840" sits next to the reviewed figures (L3454–3455). **Fix:** replace them with the 10.10/10.11 totals or cross-reference those sections.

Nothing else is missing that I could find. Every message field and column is defined, each bus has a direction, every row kind has constraints, and first/last conditions are given or explicitly absent.

## D. Arithmetic

Summing the per-AIR tables gives exactly the stated totals:

| Key | AIRs | Columns | Slots | Constraints |
|---|---:|---:|---:|---:|
| L | 47 | 1,958 | 635 | 2,656 |
| J0 and J (each) | 45 | 1,834 | 636 | 2,600 |

I re-derived every custom AIR row from its column list, interactions and equations, and all match:

| AIR | Columns / slots / constraints |
|---|---|
| L1 | 56 / 25 / 42 |
| L42 | 44 / 4 / 56 |
| L43 | 45 / 5 / 38 |
| L44 | 26 / 3 / 1 |
| L45 | 77 / 18 / 3 |
| Double path (L46, join42) | 76 / 7 / 62 |
| Join AIR 0 | 71 / 69 / 160 |
| J1 | 39 / 40 / 34 |
| join44 | 51 / 12 / 43 |

The stock rows 3–41 sum to the measured 1,561 columns (L) and 1,550 (joins), with 502 slots each.

All limits hold:
- AIRs at most 50, columns at most 2,000.
- At most 78 slots and 282 constraints per AIR.
- The longest custom message has 33 fields (Double).
- The highest custom degree is 3: `v(n·inv−b)` and the gated first/transition rows.

The common-frame claim follows from 10.7 (L2939–2944): more than 44 child AIRs selects the nine-column encoder, and both L (47) and the joins (45) are in 45…54. The joins' stock widths are still the measurements taken over a 46-AIR L. The document already defers re-measuring with the 47-AIR L to B2 (L3996).

## E. The claim in 5.2 and 7.2–7.4

The 7.4 argument proves the 7.2 claim as stated.
- **Fold lemma:** it covers the stop, divergence and exhaustion cases.
- **Link case:** it covers the sibling, d and X sub-cases, including E. The candidate list holds every extracted import triple, and each has a witnessed path.
- **Induction:** it runs over recorded hash calls, with uniqueness of each record enforced by (a). Each rule's "listed and reachable from before ⇒ listed and reachable from after" step holds, including the two-child Replace through D.
- **Sampling:** it loses only a polynomial factor, which "non-negligible success" covers.

Every assumption it uses is listed in 5.3–5.4 and 7.4(a)–(c): extraction, K rule soundness, the composition assumption (question 23), and the pinned keys. No sentence relies on mere existence of an opening. The remaining "is under" phrasings (7.5 planner, 7.7, 8.11 L1257) are informal, and L481–482 and 7.1 define them as exhibited paths. Minor: L484 and 8.11 say "core is valid", while 7.1 L457 makes validity a property of the triple. **Fix:** say "triple" in both places.
