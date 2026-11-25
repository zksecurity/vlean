# Review: Phase D proposals in DESIGN.md (diff against 398f744)

**Scope.** I read the two new Phase D subsections (DESIGN.md:1163–1212 and DESIGN.md:8266–8313) and Appendix A rows 107–108. I checked them against `air.rs`, `store.rs`, `axiom.rs`, `air/group.rs`, `lib.rs`, the max call sites in `rule/{product,natural,family,simplify}.rs`, and `RangeAir` in `vlean-spike`. I only read files. I ran no builds, proofs or tests.

**Verdict.** I found no soundness defect in either proposal. One part of the argument is wrong: the bounded-integer subsection says its new encoding needs bounded operands, and on that basis it keeps an exception for product-step. That premise is false (finding 1). There are also two clarity points about which direction of the equivalence needs which condition, and some notes for implementation and bookkeeping.

---

## 1. Bounded integer gadgets: the new encoding does not need operand bounds (substantive)

On enabled rows the proposed encoding gives exactly the same constraints as the current one, for any field values of a and b:

- **`max` / `maximum`.** With q boolean and p = q(a−b), the range argument is 2p−(a−b) = (2q−1)(a−b). That is a−b when q=1 and b−a when q=0. The current gadget (`air.rs:558–591`) range-checks the same quantity on the same branch: `le(left, b, a)` is `range(a−b)` and `le(right, a, b)` is `range(b−a)`. Its output equations are out=a when q=1 and out=b when q=0, and out = b+p gives the same values.
- **`max_by`.** The argument 2p−d−(1−q) is d = ka−kb when q=1 and kb−ka−1 when q=0. The current gadget (`air.rs:572–581`) checks `le(left, kb, ka)` and `lt(right, ka, kb)`, which are the same two values.

So each encoding maps to the other row by row, with q equal to the old `choose_a`, and no bounds are involved. The fact that P > 2R and operands are below R only tells us the accepted value is the true integer maximum. The old gadget already depended on that, and the existing doc comment on `max_by` (`air.rs:570`) already states it.

What this means for the text:
- Drop "For bounded operands" as a precondition, and state the equivalence without conditions.
- The **Product-step row is unjustified.** If nu+1 = R, both encodings accept and reject exactly the same witnesses, so keeping "both original maximum gadgets" there buys nothing and leaves an extra code path. Remove it.
- The call-site table is not needed for this change. If you want to keep it, present it as the existing semantic obligation "these maxima are integer maxima", not as something the new encoding requires. I spot-checked several rows and they are accurate:
  - Level providers range-check lpb (`store.rs:265`).
  - Array nil zeroes its attributes, and the prefix satisfies `lt(prefix, id)` (`store.rs:337–343`).
  - The NAT/STR case range-checks x (`store.rs:180–183`).
  - Every Expr provider range-checks lbr, fvb and lpb (`store.rs:138–140`).

The degree claims hold:
- The product definition is degree 2.
- `gate·(2p−(a−b) − lo − 65536·hi)` is degree 2.
- `gate·q(q−1)` and the `max_by` payload equation `gate·(q(a−b) − (out−b))` are degree 3. `Spec::polynomial` can express both.

## 2. `maximum` on inactive rows: the value changes, but every consumer is gated

Today, when gate=0, `maximum` returns exactly `a`, because `right = gate − gate·q = 0`. The new expression b + q(a−b) is unconstrained there, since q is only checked as boolean under the gate. The proposal states the obligation ("all consuming uses … must be inactive there"), and I confirmed it holds at every current call site:
- `store.rs:216–218`: consumed by `s.max(&g, …)` under the same g.
- `product.rs:98–99`: the result is fed to another `maximum` and to `need(NatProductInner)` under `self.g`.
- `natural.rs:114`: `less_than(&self.g, …)` and `need` under `self.g`. Its only ungated use is the product column `and(g, lt)`, which is 0 when g=0.
- `natural.rs:217–218` and `natural.rs:289–290`: `need` under `self.g`.
- `family.rs:1003`: `need(LocalsAfter)` under `self.g`.

No current consumer depends on the old "returns a" behaviour.

## 3. Range12 split: correct

- The old lookups of hi and 16·hi on Range16 force hi ≤ 65535, so 16·hi < P, and therefore 16·hi ≤ 65535, i.e. hi ≤ 4095. Every hi in 0..4095 satisfies both old lookups. The largest value, 65535 + 65536·4095, equals 2^28−1.
- Pinning the first row to 0, stepping by +1 and pinning the last row to 4095 forces height ≡ 4096 mod P, so the height is 4096 because heights are below P. The same argument already appears in `RangeAir` (`vlean-spike/src/kernel/airs.rs:147–153`).
- `canonical_split` (`air.rs:673–681`) and the digit lookups in `nested/publish.rs:481–488` call `split` or `Bus::Range` directly. The proposal correctly leaves them unchanged.
- Going to 225 AIRs is within the 256 limit.

Notes for implementation (not defects in the specification):
- `RangeAir` hard-codes `bus::RANGE`. It needs a bus parameter, and `Bus` needs a new variant.
- `lib.rs:137–175` assumes two fixed AIRs before the tables (`index − 2`, `index + 2` in `air_name`, `group_members` and `locate`). A third fixed AIR shifts those offsets.
- Two passages will be stale once this is implemented: DESIGN.md:8249–8251 ("A single 16-bit table … scaled by 16 in a third lookup") and the sentence at DESIGN.md:9440. Update them when the change lands rather than leaving both descriptions side by side.

## 4. Repeated store records: correct; say which direction needs the scoping condition

**Uniqueness.** I confirmed these are the only providers on the stores: `Bus::Expr` (four arity AIRs, `store.rs:244`), Level (`:314`), both arrays (`:356`), Slot (`:400`) and AxiomSet (`axiom.rs:46`). Rule `give` and judgment `provide` use other buses.
- Each of these AIRs uses `sequence`. `sequence` forces valid rows to form a prefix (`has_next` is 0 when `valid`=0) with strictly increasing seq that is range-checked.
- For Expr, the ids 4·seq + tag are pairwise distinct as integers below 2^30 < P. `store.rs:137` also range-checks the full id.
- With §8.2 membership, every live lookup of an id returns the same payload.

**Direction new ⇒ old (soundness).** This direction needs no condition. Duplicate the payload columns and add one to the multiplicity for each restored demand. Every old constraint is then satisfied, because the new system only adds identifications.

**Direction old ⇒ new (projecting an arbitrary old witness).** Only this direction needs the condition "uses of the payload are scoped to its lookup gate, including downstream columns", because on rows where the gate is 0, two old payload copies can differ. The text is correct as written, but it does not say which direction needs the condition. Say so, because the condition is non-local and hard to audit automatically.

It may also help to note that completeness for the honest prover holds without the scoping audit. `Spec::witness` fills `Column::Record(bus, id, i)` from `records[(bus, eval(id))]` (`air.rs:750–752`), so two Record columns with the same id already hold equal values on every row, including inactive ones. Since the cache only merges columns with the same normalized id, the honest witness is unchanged apart from multiplicities.

**Other points I checked:**
- `E` does not merge like terms. `Add` and `Sub` just extend `terms` (`air.rs:269–285`). The specified normalization (offset, plus summed coefficient per tagged cell) is therefore necessary, and it is enough. Comparing gates structurally is conservative.
- Doing the reuse before group construction matches `group.rs`. Members are built from their own `Spec`s, so a merged lookup is one slot belonging to one member. The multiplicity-guard check, the silent-padding check and row 49 still apply unchanged.

## 5. Binary expression rows: correct

- Each `g_k = valid · z_k`. On padding it is 0. On a live row exactly one is 1, because tags are distinct and `recognized = valid` (`store.rs:243`). So G and B are boolean.
- APP: B=0, so t = B(1−z) = 0 whatever z is. LAM/PI: t = 1−z, which reproduces `pred` (`air.rs:593–596`), including when `b.lbr = 0`.
- The shared parts match the existing per-kind code:
  - `lt(x,id)` and `lt(y,id)` are `range(id−x−1)` and `range(id−y−1)`;
  - the two Expr records;
  - three `max` calls;
  - `AxiomUnion [expr.ax, a.ax, b.ax, 0]` with count G (the old `extra_ax` is `c(0)` for these kinds).
- Inactive witness:
  - On FVAR and CONST rows, the shared Record columns are filled from whatever `x` and `y` evaluate to, or 0. All shared counts are 0.
  - Product, Zero, Inverse and Smaller columns are computed without a gate.
  
  This matches the claim that "filling inactive products consistently" is all that is required.
- Degrees: G and B are affine in product columns. The lookup boolean check G(G−1) is degree 2, the B-gated zero test is degree 3, and the `max` products are degree 2.
- `expression-*` uses `sequence`, which reads next-row cells, so it cannot be a group member. The "standalone store AIR" premise for row 108 holds.

## 6. Appendix A rows 107–108 (bookkeeping)

- Both rows give "Coordinator" as their source. Existing rows either quote the user or say "Draft choice in …". Row 108 says "The owner approved", so the source should quote the user's words, as rows 104–106 do.
- If row 107 was not put to the user, add it to the "Rows 19 to 21, … were written into the draft without being put to the user" list after the table.
- The content matches the proposals. Row 49 still forbids shared slots between group members, and the store AIR is not a group member.

---

**Summary of requested edits**

1. In the bounded-gadget subsection, state the equivalence without conditions. Delete the product-step exception. Recast or drop the call-site table as the existing integer-max obligation.
2. In the store-record subsection, say that only the old ⇒ new direction needs gate-scoped uses, and optionally note that honest completeness follows from how Record columns are filled.
3. At implementation time, update DESIGN.md:8249–8251 and DESIGN.md:9440 for the Range12 bus. Parameterize `RangeAir`'s bus and fix the fixed-AIR index offset in `lib.rs`.
4. Correct the sources for Appendix rows 107 and 108.
