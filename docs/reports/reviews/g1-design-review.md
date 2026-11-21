# G1 native checker design review at `f139d6a`

## Scope and method

This is a review of the proposed G1 native checker design, made before
implementation, against commit `f139d6a` ("Isolate open expression hashes and
close the judgment entry design review"). The proposal under review, as given
to me:

> Backwards-compatible ordered typed boundary occurrences; authenticate reached
> slots in an independent traversal of operands including carried types; exact
> ranked tuple lookup at the specified rank for exports, and seed import tuples
> at zero; keep the closed digest computation isolated; reject block admissions
> with judgments.

Read:

- DESIGN.md §5.1, §5.2 and §5.3 (for context) and all of §8.14.
- docs/hashing.md §2 (binding), §4, §4.1 and §7.
- docs/rules.md §4 and §4.1, §10 (batch boundary) and §14 (field schemas,
  including §14.2 and §14.3), plus the `rule-fields.json` inventory names.
- ROADMAP G1–G2.
- Native code at `f139d6a`: `vlean-cert/src/lib.rs`, `width.rs` and
  `schema.rs`; `vlean-refcheck/src/lib.rs`, `boundary.rs`, `digest.rs` and
  `stores.rs` (expression validation); in `ranked.rs`, the `Facts` store,
  `validate`, the admission branches and `Replay::premise`; and the
  `scope-clear`/`contains-*` structural rules.

I made no builds, commits or other edits. Two commits landed on `main` while I
was reviewing: `4b2c01d` ("Encode structural free variables and typed
judgment entries") and `6d5fa31` ("Carry ordered typed boundaries alongside the
legacy certificate encoding"). They are not the subject of this review. I read
only their `vlean-cert` and `vlean-hash` interface diffs, to check that they
are consistent with the findings below. The last section has those notes. I
did not review their tests or vectors.

## Verdict

**The proposal is sound in outline, and I found no counterexample to its
compatibility with the trusted calculus or with structural free-variable
identity (decision 94).** It is still too terse to implement safely. Two
phrases, "authenticate reached slots" and "reject block admissions with
judgments", each hide a predicate. Choosing that predicate wrongly would make
the native checker accept a certificate that §8.14 rejects. Finding 1 also
names a transported field that must not be trusted. I recommend that findings
1–4 be written into the G1 design (or into the code's doc comments) before
implementation. Findings 5–8 are clarifications, and 9–11 are nits. One
specification point needs an owner decision (question Q1).

A useful structural fact about the existing checker frames everything below.
At `f139d6a` **every slot is either `Imported` (and `Boundary::new` requires
exactly one declaration opening for it) or `Admitted { rank }` (and
`Boundary::finish` requires a valid admission row at that rank)**. So in the
native checker, "authenticating" a reached slot never means discovering an
unopened slot. It reduces to a **role and rank predicate** on slots that are
already well formed. The traversal exists so that the predicate is applied to
every slot the operands reach, including through carried types and
projection owners, and not only to the slots a rule happened to look up.

## Findings

### 1. (Must) Recompute the judgment core; never use a transported one

rules.md §14.3 says: "Recompute address, info, empty-set digest and core
from these fields. If transport includes cached digests compare each with its
computed value. No free-form core field can provide a bus fact." The proposal
does not mention this. The transport that has now landed
(`ImportEntry::Judgment { opening, core }`) carries a `core: Digest`. The
checker must:

- compute the core from `(kind, kl, kr, open(left), open(right))` with
  `hash::judgment` and `hash::core(address, info, AXSET-empty)`;
- require it to equal the transported `core`, or else ignore the transported
  value;
- feed **only the computed core** into `import_fold` and `CheckedBatch`.

If this check is missing, a certificate can absorb an arbitrary core into the
import chain while seeding a different local fact at rank 0. Link would then
authenticate the wrong leaf. This is the most likely implementation slip,
because declaration imports today *do* take `import.address` and
`import.info` from transport. They are safe only because `check_import`
recomputes or binds them for each kind.

### 2. (Must) Slot authentication differs for imports and exports

"Authenticate reached slots" has to be the following asymmetric predicate
(§8.14 Binding and scope; rules §10). Let `S(J)` be the set of slot ids
reached from both operands of J. The traversal follows `Const.slot`,
`Proj.structure`, every child (`App`, `Lam`/`Pi` domain and body, `Let` type,
value and body, `Proj` target) and **`Fvar.ty` recursively**. Level operands
of LvlLeq reach no slots.

- **Judgment import.** Every `c ∈ S(J)` must have `role == Imported`. The
  existing `Boundary::new` invariant then supplies its rank-zero declaration
  opening. An `Admitted` slot is rejected even if its computed address equals
  some imported address.
- **Judgment export at provider rank r.** Every `c ∈ S(J)` must be either
  `Imported`, or `Admitted { rank: q }` with **`q < r`** and with
  `facts.admitted(c, q)`. The second condition is redundant with `finish`,
  but it is cheap and local.

The strict `q < r` condition matters only because some rules do not look
constants up. The smallest instance:

```
slots:  d  = Admitted{rank: 3}, definition, d := Nat.zero (Nat imported)
row 1:  red-beta @1   Red((λ x:Nat. x) d, d)          -- no premises
row 3:  adm-def  @3   Admitted(d)
export: Judgment(Red, (λ x:Nat. x) d, d, provider_rank = 1)
```

Every row replays and `d` has a valid admission. A checker that only asks "is
the slot admitted?" accepts this certificate, and §8.14 ("This ordering also
applies when the deriving rule inspects only constant syntax") rejects it.
I could not turn this into a false leaf inside a single batch. Each witnessed
admission is valid on its own, and red-beta is unconditional syntax. But the
rank induction of §8.14 Composition interprets the fact at rank 1 in an
environment that does not yet contain `d`, so accepting it breaks the
specified argument rather than a known exploit. The native checker is K's
reference, so it should match the specification exactly. This certificate
must be a `judgment_boundary` negative fixture, and its passing twin
(provider rank 4, with red-beta placed at rank 4) a positive one.

The import side has a similar minimal fixture. A consumer imports
`Red((λ x:Nat. x) d, d)` while admitting `d` itself. The checker must reject
it even though no rule in the consumer looks up `d`.

Implementation note: the open hasher (finding 4) already visits every node,
so it can collect `S(J)` at the same time. If it reuses closed digests for
`fvb = 0` subtrees (the permitted bridge), it must still **descend into those
subtrees for slot collection**. §8.14 says: "Such reuse still requires the
public-slot checks below throughout the closed subtree." A cache keyed by
expression id that returns a digest without the slot set breaks this. Cache
`(digest, slot set)` pairs, or run the slot walk separately with its own
visited set. The proposal says "independent traversal", which is the safe
choice. Keep it.

### 3. (Must) Define the block-exclusion predicate, cover imports, and check it batch-wide

§8.14: "K forbids any judgment boundary in a batch that admits an inductive
block, including direct and nested blocks." The native predicate should be:

> the boundary has at least one judgment occurrence (**import or export**) ∧
> the batch admits an inductive block

where "admits an inductive block" is the disjunction of these two conditions:

- some slot has `role == Admitted { .. }` and `kind ∈ {Inductive,
  Constructor, Recursor}`;
- some rule row is one of `adm-empty`, `adm-direct`, `adm-direct-prop`,
  `adm-family-type`, `adm-family`, `family-ctor`, `adm-family-block`,
  `admission-span`, `adm-nested-block`, `nested-publish-*`, `nested-spec-*`,
  `nested-map-seal` or `nested-ctors-seal`.

Points the proposal should state explicitly:

- **adm-empty counts.** A constructor-free family is a block (rules §9.1),
  even though `is_point_admission` groups it with point admissions. A
  predicate written as "not a point admission" would therefore miss it.
- **Imports count.** The listed negative test "a block admission importing a
  judgment about its own type" needs the exclusion to fire on an import-only
  batch. The import rule of finding 2 would usually reject it as well, but it
  does not when the batch both imports and re-admits the block's address
  under two slot ids.
- **Imported block members are allowed.** "A batch may use imported
  inductives." The slot condition must test the `Admitted` role, not the
  kind alone.
- **Quotient admissions are allowed** (§9.4). `adm-quot-*` and the
  `Quot*` slot kinds must not trip the predicate.
- **The check is batch-wide and independent of the exports.** It must not
  depend on whether a block member is exported or whether a judgment
  mentions it. Native replay checks every row, including unused rows, so
  testing rule names is cheap. The slot condition alone is probably
  sufficient at present, because every block rule requires such a slot. The
  rule-name condition is belt and braces against a future rule that admits
  block-like private data under another slot kind.

### 4. (Must) Specify the isolated open hasher

"Closed digest computation kept isolated" is correct. The design should say
what the isolated object may read and must never write:

- It has its own cache keyed by expression id. It **never inserts into
  `Digests::values`** or `block_values`, and it is never consulted by
  `Digests::{expr, address, block_expr, declaration}`, `rec_rule`,
  `check_import`'s type and value bindings, `seed_publication` or
  `family_block`/`direct_block`. Those paths must keep rejecting `Fvar`.
  At `f139d6a` they do so through `push_children` ("cannot digest a free
  variable"). G1 should add a regression test at each of the closed use
  sites listed in §8.14's negative tests.
- At `Fvar { level, ty }` it computes `hash::expr_fvar(level,
  open(ty))`, reading both fields from **that row**. Store validation
  already guarantees `lbr(ty) = 0`, `fvb(ty) ≤ level` and `ty < id`, so the
  recursion terminates and no extra check is needed. A transported or cached
  per-occurrence level or type field must not exist. If one is added, it must
  be compared with the row (§8.14 negative test: "a level or carried type in
  an EXPR_FVAR header/payload that disagrees with its store row").
- At `Const` and `Proj` it uses `Digests::address(slot)`, the same address
  that the closed path and the declaration-import chain use. This matters
  for imported block-member kinds, whose address is the transported
  `import.address` and is not recomputed.
- It may bridge to `Digests::expr(id)` only when `fvb(id) = 0`. It never
  produces `EXPR_SELF` (§4.1). Because of the block exclusion, `block_expr`
  is never involved.
- Both expression operands must have `lbr = 0`. Ranked replay already
  enforces this for local conclusions (`ranked.rs`, at the end of
  `validate`). Imports need the check explicitly.

### 5. (Clarify) Exact lookup: state the bounds and which facts it may match

"Exact ranked tuple lookup at specified rank" matches the existing
`Facts::judgments: FxHashSet<(Fact, u64)>`. The export check is
`judgments.contains(&(fact(J), r))` with:

- `0 < r < 2^rank_bits`. The width check (`natural`, < 2^28) equals the
  replay limit only at the default 28 bits. `check_with_rank_bits` can
  narrow the limit, so refcheck must enforce its own `rank_limit`, as it
  does for rule ranks;
- `fact(J)` mapping only the five kinds: Check, Infer, Red, DefEq and
  `Leq(u, kl, v, kr)`. `LevelArraysEqual`, `ConstType`, `ConstValue`,
  `Admitted` and all structural facts are unreachable from a boundary
  record;
- operands in catalog order. DefEq is not symmetrized: `DefEq(a,b)` does
  not satisfy an export of `DefEq(b,a)`. That is completeness only, and it is
  intended.

Rank 0 already plays two roles in `Facts` (`import_type`/`import_value`), and
the import facts reuse it. `Replay::premise` accepts rank 0 because it only
requires `rank < self.rank`, with `self.rank ≥ 1`. So "seed import tuples at
zero" works unchanged and, because exports need `r > 0`, re-exporting an
import is impossible. I checked the ranked replay for any special handling of
premise rank 0 and found none (`rank == 0` appears only in the slot-rank
validation in `stores.rs`). The only side-effect insertions into `judgments`
are `ConstType`, `ConstValue`, `Admitted` and the inductive or recursor data
facts, never one of the five kinds. Every exportable fact is therefore a
replayed conclusion.

### 6. (Clarify) Validate imports by schema, and state the duplicate policy

The design should list the import-side checks, all derived from
`rule-fields.json` `judgments`:

- For kinds 1–4, both ids are in the expression store, `kl = kr = 0` and
  `lbr = 0`.
- For kind 5, both ids are in the level store, and `kl` and `kr` are
  `natural` (< 2^28 at the width check, and below `SMALL_LIMIT` for
  hashing). They should also be bounded by whatever offset range K
  will range-check (hashing §4.1 calls it "R"; see S2 below), so that native
  replay and K accept the same set.
- Unknown kinds are rejected (serde already does this).

On duplicates:

- Declaration imports keep the existing "duplicate import opening for slot"
  rejection, applied to declaration entries only.
- Judgment imports **may repeat**, with each occurrence absorbed (rules §10:
  "every such provider is absorbed, even with repeated cores"). The fact set
  is idempotent.
- Declaration exports keep the "duplicate export slot" rejection, which
  preserves legacy behaviour.
- Judgment exports may repeat. Hashing §7 allows repeated cores, and
  rejecting them would be a harmless completeness choice. Pick one and test
  it, so that native replay and K agree.

### 7. (Clarify) `CheckedBatch` must carry the occurrence type

`CheckedBatch { imports: Vec<Core>, exports: Vec<Core>, .. }` loses the
declaration/judgment distinction. Several crates consume it: `vlean-plan`
(`pipeline.rs::check_cert`, `select.rs`), `vlean-coverage` and the tests in
`vlean-join`, `vlean-link` and `vlean-spike`. Today they assume that every
import core is a declaration. Add a typed sequence (for example
`Occurrence::{Declaration(Core), Judgment { kind, left, right, kl, kr, core }}`
with operand digests). Keep `import_chain` and `export_root` as they are. Any
consumer that is not yet judgment-aware should then **reject** judgment
occurrences rather than silently treating their cores as declarations.
`vlean-verify` does not depend on refcheck, so this is not a trusted-base
issue. It does stop G3 from accidentally interpreting a judgment core as an
interface triple. §8.14 Publication requires G3 to reject a judgment in
either publication check.

### 8. (Clarify) A legacy certificate and its mixed spelling must be equivalent

Backwards compatibility should be tested as an **equivalence**, not only as
"old inputs still decode". Write a declaration-only certificate once with the
legacy `imports`/`exports` and once as a mixed boundary containing only
declaration entries. The two must give identical `CheckedBatch` values (cores,
chain and root). The checker must take the **ordered mixed sequence** for the
chain. A helper that filters the declaration entries out of the mixed sequence
(as `declaration_imports()` now does) is fine for per-slot checks, but it must
never be used to build the import fold of a mixed batch.

### 9. (Nit) Choose how to treat `bind_type = false`

A judgment can mention an imported slot whose import binds neither its type
nor its value. This is correct: the address alone denotes the declaration,
and the consumer gains no `ConstType` from the judgment. Say so, so that no
one "tightens" the rule to require `bind_type`.

### 10. (Nit) Pin the error order in negative tests

Several negative fixtures can fail for more than one reason. For example, a
block batch with a judgment import about an admitted member is rejected both
by finding 2 and by finding 3. Check the block exclusion first (in
`Boundary::new`, before any hashing), then schema, then slot role and rank,
then the core comparison. Each fixture then asserts on a specific message and
cannot pass for the wrong reason.

### 11. (Nit) G1 also includes hashing vectors

ROADMAP G1 includes Rust and Python vectors and the field catalog, not only
replay. The proposal covers only replay, so it should say that the six vector
classes of hashing §4.1 come first. Those are: a closed fact, an open
dependent type with a same-level tie, repeated occurrences of one variable,
duplicate rows for the same carried type, different levels or types, and
LvlLeq with unequal nonzero offsets. The replay fixtures then reuse those
digests.

## Compatibility with structural free-variable identity

I tried to falsify compatibility in both directions.

**Can native replay derive a fact that becomes false when duplicate-id
variables are identified?** Native facts are keyed by store ids. Identifying
two ids that denote one `(d, A)` key can only *add* derivable equalities.
It can never relabel a derived fact as a different structural statement.
The rules that could be sensitive are the ones that conclude from id
*disequality*:

- `abs-keep`. It keeps a copy `y ≠ x` (by id) at the same level, and the
  result's `fvb(B) ≤ d` check then rejects the row. So the duplicate costs
  only a derivation.
- `contains-*` with `bit = 0`. It is used positively in
  `family-fields-*`, and rules §4.1 covers the seal argument.
- `scope-clear`'s `Member(slot, hidden, 0)`. This is slot-id
  non-membership, and it is used only in nested admission.

The last two live only in block admission, which the exclusion keeps out of
every batch with a judgment boundary. They remain covered there by the G0
argument. No typing, reduction or equality rule concludes from an id mismatch.
Everything else needs a positive id match (`optional_red`, `optional_eq`,
`abs-hit`, `Inst` and the like), and a positive match implies equal
interpretation.

**Can a boundary transport a fact into a context where it is false?** The
open digest binds, recursively, the level and structural type of every
reached variable. Equal digests therefore give structurally equal operands
and supports (hashing §2 binding assumption). The consumer's ids are
irrelevant, because the consumer's record names its own ids and the native
check recomputes the digest from them. The smallest interesting cases all
behave as specified:

- **Duplicate type rows.** The producer exports `Check(fvar(3,#5), #5)` with
  `#5 = Nat`. The consumer imports `Check(fvar(3,#9), #12)` with `#9` and
  `#12` both separate `Nat` rows. The digests are equal, so the import is
  accepted, and it denotes the same variable and type. Required positive.
- **Same level, distinct types.** The digests of `fvar(3, Nat)` and
  `fvar(3, Bool)` differ. A fact about one cannot discharge a premise about
  the other. Required positive: both may occur in one fact. Mutating one
  carried type changes F, which is the required negative.
- **Carried type reached through another local.** `y = fvar(4, P x)` with
  `x = fvar(3, Nat)`. Mutating `x`'s carried type changes `open(y)` through
  `open(P x)`. Required negative.
- **A duplicate id of the binder variable in the consumer.** The consumer
  imports `Check(b', B')` where `B'` contains `y`, a different id with the
  same key as the variable `x` that it is about to close. `Abs(B', [x], d, 0)`
  keeps `y`, so `fvb(B) ≤ d` fails and check-lam is rejected. This is
  completeness only. The fix is for the cutter to preserve within-piece id
  sharing (§8.14 Cutting), and the checker does nothing special.

I found no smallest counterexample to compatibility. The only "near misses"
are the completeness costs above, which are intended.

## Validity of the specification itself

**S1. The rank condition for admitted slots is necessary for the stated
argument, but no exploit is known.** See finding 2. The specification is
self-consistent. It should note, as it does for the support invariant, that
the condition keeps the rank induction honest rather than blocking a known
attack. That way a future optimizer will not drop it as redundant with
`finish`.

**S2. "R" is overloaded in hashing §4.1.** "R−1 for tag 27" bounds the
fv-level, while "4+R² for 90" counts the offset pairs of LvlLeq. Both are
header-domain counts for the §2 collision estimate, not ranges that K checks,
yet K's actual offset range is never stated. Name the two bounds separately
and state the LvlLeq offset range that K will range-check, so that native
replay can reject the same inputs (finding 6).

**S3. Whether an admission must be exported is unstated.** See Q1 below.

**S4. The domain separation of a declaration import against judgment cores
holds at the core level, not the address level.** This is not a defect, but
the negative test "Substitute a judgment opening for a declaration core and
conversely" should be read as a core-level test. For `Inductive`,
`Constructor` and `Recursor` imports, `check_import` takes the transported
address without recomputing it (it is opaque by design). So a local import
whose address happens to equal some `ADDR_FACT` digest is *locally*
accepted. Its core still differs from every judgment core, because the
`INFO_*` tag differs from 73, so nothing is confused. Rejection then belongs
to Link and the before root. A G1 test that expects local rejection of that
address-level substitution would be wrong.

The remaining statements in §5.1, §8.14, hashing §4.1 and rules §10/§14.3
are mutually consistent and match the code paths they describe. They cover
the orientation of the support invariant, rank-zero imports, positive-rank
exports, the treatment of axioms, and closed-only buses. I found no
internally contradictory requirement.

## Question for the owner

**Q1. When a judgment export reaches a slot admitted in the same batch, must
that slot also be exported by the batch?** §8.14 says "a completed public
admission" and §5.2 says "the export data of the reached admissions".
Admissions are interpreted by witnessed extension (§5.3 layer 2), so
soundness does not need the export. A consumer can never import the judgment
unless some batch publishes the declaration, and the G3 cutter is already
required to "export all declaration dependencies of a judgment import before
its consumer".

- (Recommended) **Do not require the export in native replay or in K.**
  Let G3's planner enforce publication. This keeps K's binding local, with
  no lookup into the export tree.
- Alternatively, require the export, which makes the checker reject an
  unusable judgment earlier at the cost of an extra K constraint.

Either answer is sound. The text should say which one was chosen.

## Notes on the commits that landed during review (interface only)

These are not part of the design review. I list them because they bear on
the findings above.

- `ImportEntry::Judgment { opening, core }` carries a transported core, so
  finding 1 applies directly.
- The bincode magic `VLCJ` followed by eight `0xff` bytes makes the
  legacy expression-row count `u64::MAX`, which cannot fit under the size
  limit, so the two formats cannot be confused. In JSON, `"boundary": null`
  decodes as legacy. That is semantically harmless, but it is a second
  spelling. Consider rejecting an explicit `null` if "no ambiguous inputs"
  is meant strictly.
- `check_boundary_format` is enforced in `read`, `write` and
  `validate_widths`. Refcheck calls `validate_widths` first, so a
  `Certificate` built in memory (bypassing `read`) is still covered. Keep
  it that way.
- `declaration_imports()` and `declaration_exports()` drop the ordering
  between declaration and judgment entries. See finding 8.
- `hash::judgment` accepts any offsets for kind 5. The kind 1–4
  zero-offset rule is enforced there, which matches hashing §4.1.
