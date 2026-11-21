# G1 derivability review (pair reviewer, source and metatheory level)

Scope: DESIGN.md 5.1, 8.7, 8.14 and 8.14.1; docs/rules.md sections 1–6.2, 7.2–7.3, 8 (projections,
structure eta, unit-like) and 9 (admission). The review was done on paper at 8767b93. It used no
crafted certificates, builds or reproductions. "R1" and "R2" are the two repairs named in the
review brief:

- **R1.** A judgment core is valid iff a finite catalog derivation of it exists relative to the
  tree's key. Its only leaves are constant facts of authentic valid declaration cores. Imports
  compose by substituting their derivations up to structural identity.
- **R2.** Keep the 5.1 predicate. Audit and repair the proof, data, eta, sort and K-like branch
  rules, with evidence for Init use.

## Verdict

1. The 8.14.1 example is a correct counterexample to the **wording** of 5.1. It is not a
   counterexample to the catalog's own metatheory. 5.1 quantifies pointwise: "for every
   assignment to the positional universe parameters and every well-formed realization of the
   supported locals" ([DESIGN.md:221](../../../DESIGN.md)). The per-rule soundness argument in
   rules.md works generically instead: it uses lean4lean judgments at a parameter count, with
   parameters as level variables, and `instL` afterwards
   ([rules.md:1005–1018](../../rules.md)). F(u) = Nonempty.{1} (Sort u) is well-typed at u = 0
   and is not generically well-typed. The pointwise reading makes the context x : F(u)
   well-formed at u = 0. The generic reading makes it well-formed nowhere, and then the exported
   `Check(proj(Nonempty,0,x), Sort u)` is vacuous rather than false.
2. There is a **second instance** of the same pattern: `eta-data`
   ([rules.md:1478](../../rules.md)). Under the pointwise reading it lets `red-iota-eta` export a
   false `Red`. Any repair must cover both `zero(l) = 0` premises. These are the only two premises
   in the catalog that select a branch from "not identically zero" (section 4 below).
3. **R1 is sound in principle but more than is needed.** Its implication goes through only via
   a gluing lemma that is not yet stated. In its naive form ("substitute derivations up to
   structural identity") that lemma is false for two reasons:
   - (a) Two valid cores may share an address and differ in interface fields (8.9, decision 52).
   - (b) Derivations are not stable under substituting universe levels or under quotienting
     identifiers that some relations compare negatively.

   Both can be repaired, and the repaired R1 still ends with an appeal to the generic
   single-batch metatheory.
4. **R2 alone is insufficient.** Patching the two branches makes them pointwise-sound. The
   pointwise predicate still leaves a gap at every admission that uses an imported closed
   `Check`. Declaration validity needs generic typing (`VConstant.WF`), and "typed at every
   assignment" is not known to imply "typed generically" in lean4lean.
5. **Recommended repair, called R3 here.** Restate 5.1 for judgments generically: at every
   parameter count N ≥ lpb, with positional parameters as level variables, and in every context
   that is generically well-formed at N. This is exactly the induction hypothesis the existing
   rules.md metatheory already uses. The existing unsplit projection argument is then sufficient
   in substance. It needs one written data-branch lemma (section 2) and one design invariant: a
   conditional judgment is never universe-instantiated. R1 is the fallback if the owner wants
   vacuous leaves excluded altogether.

The choice between R3, R1 and R2 is the owner's decision, which 8.14.1 reserves.

## 1. What 8.14.1 refutes

Pointwise (current 5.1):

- `Infer(F(u), Sort u)` reads: for every ρ, if F(u)[ρ] is well-typed then F(u)[ρ] : Sort ρ(u).
  This is true, because the term is typed only at ρ(u) = 0, where its type is Prop.
- In the consumer, `check-fvar` gives `Check(x, F(u))` with x = fvar(0, F(u)). The context is
  well-formed at ρ(u) = 0.
- `proj-result-data` ([rules.md:961](../../rules.md)) tests `zero(param u) = 0`. This is the
  syntactic `normalizes_to_zero` attribute ([rules.md:66](../../rules.md)). The cursor selects
  field 0 of type Sort u.
- The exported `Check(proj(Nonempty,0,x), Sort u)` is false at ρ(u) = 0. The kernel rejects that
  instance.

Generic (lean4lean at count N, ≈ on levels meaning ∀ eval):

- F(u) needs Sort (u+1) ≡ Sort 1, that is ∀ls. u+1 = 1, which is false. So no generically
  well-formed context contains x.
- Both the import and the export are vacuously valid. Nothing non-vacuous follows from the
  export:
  - Every rule whose conclusion drops x obtains x's context from a checked domain. Examples are
    `check-lam` and `check-pi`, which need `Check(F(u), S)`, and that judgment is generically
    false.
  - Every rule whose conclusion keeps x stays vacuous.

The decisive difference is how the quantifiers are ordered. Under the pointwise reading, the
quantifier ∀ρ sits outside the well-formedness of the context, so a context that is well-formed
at a single ρ is enough. Under the generic reading, well-formedness is required with the
parameters as level variables.

### Second instance: `eta-data` and `red-iota-eta`

Nonempty has one parameter, no indices, one constructor and no recursion, so
`IndData = (1, 0, 1, 0)`. Take the same imported `Infer(F(u), Sort u)` and x = fvar(0, F(u)):

- `eta-data` ([rules.md:1478](../../rules.md)): zero(param u) = 0 gives `EtaData(F(u))`.
- `eta-major` ([rules.md:1470](../../rules.md)): `Infer(x, F(u))` comes from infer-fvar. With
  `EtaFields(Nonempty, x, [proj(Nonempty,0,x)], 1)` this gives
  `EtaMajor(x, Nonempty.intro (Sort u) (proj(Nonempty,0,x)))`.
- `red-iota-eta` ([rules.md:1330](../../rules.md)) on `Nonempty.rec … minor x` takes the rule
  item rhs `fun α motive minor val => minor val` and yields
  `Red(e, minor (proj(Nonempty,0,x)))`.

At ρ(u) = 0 the subject e is well-typed and the reduct contains an invalid projection, so `Red`
is false pointwise. Under the generic reading it is vacuous, as before. The kernel's
`to_cnstr_when_structure` would see the principal type Prop and refuse. Any R2 repair that
patches only the projection branch leaves this instance open.

### Not reachable in one batch

Within a single batch the vulnerable `Infer` is not derivable. The derivable `Infer` facts for
`app (const Nonempty [1]) (sort u)` come only from `infer-app` and `infer-check`:

- `Infer`/`Check` of the constant gives `LInst` of its type, `pi (sort 1) (sort 0)`.
- No `Red` rule has a `pi` or `sort` subject: beta, zeta, delta, app, trans, iota, proj, and the
  literal and quotient rules are all on app, let, const, proj or literal nodes. So the optional
  `Red` must be skipped.
- The inferred type is therefore `sort 0`, and `Red(sort 0, sort l)` forces l to be `zero`,
  which selects `proj-result-proof`.
- That rule's field check `zero(l_field) = 1` then fails, because the field type Sort u infers
  Sort (succ u).

This settles the 8.14.1 instance under R1.

## 2. Is the existing unsplit projection metatheory sufficient?

**Pointwise induction hypothesis: no.** With premises valid only per assignment, `zero(l) = 0`
carries no information at the ρ in question, and the argument offers no case split on universe
parameters. The two `zero(l) = 0` rules cannot be discharged. This is exactly the 8.14.1 failure,
and it occurs at the rule-local step.

**Generic induction hypothesis (what rules.md 6.2 and 1005–1018 actually use): yes, with a
missing step written down.** The current text ([rules.md:990–1000](../../rules.md)) argues the
proof branch and the dependency condition. It never says why `zero(l) = 0` makes the data branch
safe at instances where the target type is a proposition. The needed lemma follows.

> **Data-branch lemma.** Assume:
>
> - Γ is generically well-formed at count N, and Γ ⊢ x : S;
> - Red(S, family), with family = c params indices and c a single-constructor owner (IndData);
> - Infer(family, S′) and Red(S′, sort l) with zero(l) = 0.
>
> Then:
>
> - (i) Γ ⊢ family : Sort l, because family is generically typed and the Infer and Red premises
>   are non-vacuous;
> - (ii) l ≈ l_c[us] by generic unique typing and sort injectivity, where Sort l_c is the owner
>   telescope's result;
> - (iii) l_c is not identically zero, since otherwise l_c[us] ≡ 0 ≈ l contradicts zero(l) = 0.
>   Note that zero(l) = 1 ⇔ l ≡ 0, by induction on the zero/max/imax/succ/param cases;
> - (iv) every field's sort is therefore ≤ l_c. For admitted owners this comes from `ctor-field`
>   (`LPos(l_i)`), `adm-direct` (`LPos(l)` when prop = 0), or `family-fields-snoc`
>   (`LvlLeq(field_level, l)`), since `family-fields-prop` needs `LZero(l)`. For imported owners
>   it comes from 5.1 clause 2 and the kernel's `check_constructors`;
> - (v) hence at every instance where family is a proposition, every field is a proof. The
>   instance of the data projection is then a legal proof projection, and data mode allows
>   dependent earlier fields only because they are proofs.
>
> The same steps (i)–(v) justify `eta-data` for structures with fields. A zero-field structure
> needs only proof irrelevance at the Prop instance.

The lemma depends only on obligations already recorded in rules.md section 7:

- unique typing and sort injectivity (`IsDefEq.uniq`, `IsDefEqU.sort_inv`, which carry `sorryAx`
  at the pin);
- the unfinished inductive environment model (`VInductDecl.WF`).

It needs no case split, no new rule and no change to K. So the projection metatheory is
sufficient for the generic predicate (R3) and for R1. It is not sufficient for the current
pointwise predicate.

There is one textual hazard. The check-sort bullet says `instL` preserves the judgments
"throughout the derivation, including premises that mentioned higher parameters". That holds
for the unconditional lean4lean facts a derivation establishes. It does **not** hold for
conditional facts or for derivations as syntax:

- **Conditional facts.** The 8.14.1 export is generically vacuous, but its u := 0 instance is
  false.
- **Derivations as syntax.** `zero(param 5) = 0` becomes `zero(zero) = 1` after zeroing, so the
  instantiated derivation picks the wrong branch.

The bullet should say to argue at a count N large enough for every premise, and to apply `instL`
only to the admission's closed, unconditional conclusions.

## 3. R1: derivability, examined

The intended proof of R1 runs as follows. Each judgment import has a derivation with
valid-declaration leaves. Glue these derivations into the batch's derivation. Apply single-batch
soundness once, which gives validity of the exported declarations. Gluing alone gives
derivability of the exported judgments.

Two consequences follow from this shape. R1-valid implies R3-valid: a derivation yields the
generic semantic statement by the existing metatheory. And R1's final step still relies on the
generic metatheory. R1 is therefore R3 plus an exclusion of vacuous leaves, paid for with the
gluing lemma below. I tried to falsify that lemma along each axis in the brief.

### 3.1 Identifier gluing and structural identity

The consumer's import row names its own store ids for the operands, e_c and T_c. The producer
derivation concludes about its own ids, e_p and T_p. Gluing needs either a map from producer ids
to glued ids or a quotient of the disjoint union.

- A plain map from producer ids into consumer ids is not well-defined in general. A producer
  node shared at two operand positions can correspond to two different consumer duplicates;
  duplicates are allowed by 8.14 and by its negative tests.
- Unsharing to trees breaks `Abs`/`abs-hit` and the `fvb` closure check. Those require id
  sharing between the opened local and its occurrences, as in check-lam.
- **A quotient by structural equality** along the operand trees and carried types works for
  rules whose id comparisons are all positive. Optional-premise skipping, `abs-hit`, Inst/Abs
  outputs, `EtaFields` with exact = 1, `CtorOf` and `Spine` survive merging, and so does
  `abs-keep`: a successful derivation keeps only variables below d, otherwise `fvb ≤ d` fails.
  Merging structurally equal nodes cannot create a cycle, and topological renumbering restores
  the store order.
- **It fails for relations that compare ids negatively:**
  - `Contains` (membership by id, [rules.md:323](../../rules.md));
  - `[x = y]` bits;
  - `A != B` in `adm-direct`;
  - `Member` by slot inside `Occurs` and `ScopeClear`.

  After a merge, a recorded output 0 may become 1. In the non-block fragment these do not occur
  in judgment, reduction or point-admission rules. rules.md 4.1 argues that `Contains` is
  semantic at accepted family seals, and `Occurs(A, block) = 0` already excludes `A` being
  `Self` in `ctor-field`. So the lemma is plausibly provable. It must still be stated, with this
  list as its checklist.

### 3.2 Constants, slots and multiple cores per address

Operands bind constants by **address**. Slots differ between the producer and the consumer, so
gluing must also merge slots with the same address. That needs structurally equal slot contents:
type, value and ax attribute.

- **Recursor infos (counterexample to naive R1 gluing).** 8.9 and decision 52 allow two valid
  cores at one address with structurally different recursor types and rules: an equivalent
  universe spelling in a specialized container. 5.1 clause 2 does not require the most general
  info either.
  - Suppose the producer imports core 1 and the consumer imports core 2, with
    `const(r, us)` in the operands.
  - `check-const` and `red-iota` in the producer derivation used `t1` and `RecItem` set 1.
  - The two slots cannot be merged, and without a merge the producer's conclusion does not
    match the consumer's import ids.
  - Structural identity of the judgment, which binds only the address, does not give
    structural identity of the derivations' constant facts.
- **Repair.** Define R1 over an *address-keyed* derivation system in which an address may carry
  the facts of several valid cores. Each such fact is sound for the same declaration by clause 2,
  so the single-batch induction still goes through. This contradicts the "slot has exactly one
  content" store discipline ([rules.md:107–118](../../rules.md)). So the abstract system R1
  quantifies over is not the set of K-acceptable batches, and the single-batch theorem must be
  stated for that larger system.
- **Ax attribute.** A producer-admitted d and a consumer-imported d share address, type and
  value, but their ax attributes may differ, because an imported core may carry a superset.
  Merging must keep the consumer's attribute. This is harmless because a judgment's derivation
  never reads ax, and the producer's own declaration exports are not part of the glued
  sub-derivation. It must be stated.

### 3.3 Staged block admissions and ranks

R1 quantifies over arbitrary derivations, so a P-assumed judgment may have a derivation that
admits a staged block, even though K forbids boundaries in block batches.

- **Rank shifting works.** Shift the glued producer derivations below all consumer positive
  ranks, and shift the consumer up by their height. This preserves strict premise order,
  `q < r`, disjoint `AdmissionSpan` intervals, point intervals and the
  `BlockDone(block, first, last)` endpoint keying of provisional facts.
- **Ranks must be unbounded.** "Relative to the key" must mean the key's paper catalog with
  unbounded ranks, store sizes and widths. Glued derivations exceed `rank_bits`, AIR heights
  and K's block exclusion, so defining R1 as "a K-accepted witness" breaks compositionality.
- **Block slots.** Merging two admissions of the same block by address hits the 3.2 problem for
  its recursors. The cleanest restriction is to define R1 over the **judgment-eligible
  fragment**: no staged or direct block admission, point admissions only, and imports at rank 0.
  Every honest K piece with a boundary is in it.

### 3.4 Dependencies and closure

- With leaves limited to valid declaration cores, the 5.1 closure condition holds for every
  constant a derivation uses, including pinned Nat and String, whose literal rules require their
  `ConstType`, and quotient members.
- Whole blocks of reached members are implied by the validity of a member core.
- A locally admitted, published dependency is a sub-derivation. It becomes a leaf only after
  merging with the consumer's import, and 3.2 covers that merge.
- R1 is monotone under well-formed environment extension, because derivations only gain facts.

### 3.5 Support and locals

- Derivable `Check`, `Infer` and `Red` satisfy support inclusion by the rank induction in
  rules.md 4, so R1 gets that clause for free.
- Freshness conditions are local (`d ≥ fvb(e)`) and structural, so gluing preserves them.
- A producer's fresh x = fvar(d, A) can merge with a consumer variable of the same key only
  under global hash-consing. Semantically they are the same variable anyway, and the producer's
  `Abs` acts on its own subject, whose structure is unchanged.
- Ties within a level need no new condition.

### 3.6 Local rule predicates

`ProjCursor`, `ProjResult`, `EtaFields`, `EtaData`, `LvlEqA` and the other helpers are internal
to derivations and travel with them. R1 adds no obligation here beyond 3.1.

### 3.7 Uniform substitution

Derivations are **not** closed under substituting universe levels:

- the `zero`/`positive` attributes and `LZero`/`LPos`;
- `LevelParams` and `m = param 0` in admission;
- `lpb` bounds;
- `lsub-param-miss` (`j != i`).

Derivations are not closed under substituting locals either, because `Abs` and `fvb` would need
rechecking. R1 composition must therefore be pure identification, as above, with no
instantiation at the boundary. 8.14 already forbids instantiation. The metatheory must also not
"instantiate the glued derivation" to the admission's count (see the textual hazard in
section 2).

### 3.8 Axioms

R1 changes nothing. The consumer's attribute walks still see every constant of its own terms.
Intermediate witnesses supply no term constant. The judgment core's axiom field is still only an
encoding convention.

### R1 summary

No falsification of the repaired R1 was found. Naive R1 fails at 3.2, and needs 3.1 and 3.7
spelled out. The repaired R1 requires three things:

- an address-keyed, multi-interface derivation system restricted to the judgment-eligible
  fragment;
- a structural-quotient lemma, with the negative-comparison checklist;
- unbounded ranks.

R1 also redefines a judgment leaf as "derivable under this key's catalog". That is acceptable,
since judgment leaves are temporary and pruned before publication.

## 4. R2: branch audit under the pointwise predicate

Classification rule: a level side condition is pointwise-safe iff its truth implies the same
property at every instance.

- `LZero`, `LPos`, `zero(l) = 1`, `positive(l) = 1` and `LvlLeq` are safe.
- `zero(l) = 0` means only "not identically zero" and is unsafe.
- `positive(l) = 0` is unsafe, but it is used only to *withhold* a flag, which gives a weaker
  interface and is harmless.

| Branch | Rule(s) | Condition | Pointwise |
|---|---|---|---|
| projection, data | `proj-result-data` | `zero(l) = 0` from conditional `Infer(family)` | **unsound** (8.14.1) |
| structure eta | `eta-data` → `eta-major` → `red-iota-eta` | `zero(l) = 0` | **unsound** (section 1) |
| projection, proof | `proj-result-proof`, `proj-cursor-proof` | `zero(l) = 1` (target and field) | safe |
| proof irrelevance | `defeq-irrel`, `adm-thm` | `LvlLeq(l, zero)` | safe |
| sorts in typing | `check-lam`/`pi`/`let`, `infer-pi` | `Red(S, sort u)`, `sort (imax u v)` | safe (no branch) |
| K-like | `red-iota-k` | declaration-level `RecK`; inferred major type | safe |
| unit-like, struct eta | `defeq-unit`, `defeq-struct` | no sort test; types compared | safe (Prop with data fields: true by proof irrelevance) |
| large elim, K flag, erasable | seals | `positive(l)` / `zero(…)` = 1 used positively | safe; block batches carry no boundary |
| imax simplification | `limax-pos` | `positive(b)` | safe |

Possible pointwise repairs:

- **`proj-result-data`**:
  - (a) require `LPos(l)`;
  - (b) or test `zero` on the owner's authenticated result sort `l_c[us]` instead of a
    conditional `Infer`. With the canonical sort, `zero(l_c[us]) = 0` implies the owner is not a
    Prop, so fields are ≤ l_c and the step is pointwise-sound. This needs the owner telescope,
    whose binders may need whnf, so it costs more than (a).
- **`eta-data`**: require `LPos(l)` or `nf = 0`. For a zero-field structure the eta step creates
  no projections and is sound at a Prop instance by proof irrelevance.

**Admission gap that R2 does not close.** `adm-axiom`/`adm-def`/`adm-thm` take `Check(t, S)` and
`Check(v, V)` premises, which may be imported. Pointwise they give only "t[ρ] is a type and
v[ρ] : t[ρ] for every ρ". 5.1 declaration validity is acceptance by the reference theory, which
is generic (`VConstant.WF`, `IsType` at u). The step "typed at every instance ⇒ typed
generically" is not a lean4lean lemma.

The obstruction is real. Conversion at an instance may use proof irrelevance where a sort
becomes 0, and a finite set of level non-identities need not have one assignment that falsifies
them all at once (u ≤ v and v ≤ u, for example). I found no closed counterexample, but I have no
proof either. So R2 needs either this uniformity theorem or a ban on imported premises at
admissions. The ban would remove the main use of G.

**Init evidence for R2.** The repository records rule heights only, for example
`proj-result-data` at padded heights 128/64/32 in `greedy-init-s2/measurements.json`. There is no
breakdown by `positive(l)`, so no evidence on R2's completeness cost exists yet.

My expectation, unmeasured, is a small cost. Lean's elaborator rejects non-Prop result universes
that may be Prop unless `bootstrap.inductiveCheckResultingUniverse` is off. So owners with ≥ 1
field whose sort is neither `LPos` nor `LZero` should be rare. `PUnit.{u} : Sort u` is the known
Init exception. It has zero fields and therefore affects only `eta-data`, and repair (b) above
covers it.

The decisive measurement is a recorder count over Init and Mathlib certificates: the number of
`proj-result-data` and `eta-data` rows with `positive(l) = 0`, split by field count.

## 5. R3: the generic predicate (recommended)

Replace the universe clause of 5.1 for the four expression judgments with the following.

For every parameter count N ≥ the judgment's lpb, including carried types, with positional
parameters as level variables, and for every context generically well-formed at N realizing the
support:

| Judgment | Meaning |
|---|---|
| Check | Γ ⊢_N e : T |
| Infer | if ∃A. Γ ⊢_N e : A, then Γ ⊢_N e : T |
| Red | if Γ ⊢_N e : A, then Γ ⊢_N t : A and Γ ⊢_N e ≡ t : A |
| DefEq | if both sides are typed, then ∃C. Γ ⊢_N a ≡ b : C |

`LvlLeq` is unchanged, because ∀ eval already is the generic meaning. The support, extension,
binding and closure clauses are unchanged.

Consequences:

- **The 8.14 composition argument goes through unchanged.** A rank-0 import now supplies exactly
  the induction hypothesis that a local derivation supplies under the existing metatheory, and
  it needs no gluing. The 3.1, 3.2 and 3.7 obligations disappear, and so do the multiple cores
  per address (each is semantically sound for the address).
- **Both instances in section 1 become vacuous.** The data-branch lemma from section 2 must be
  added to rules.md 6.2 and to the structure-eta soundness paragraph.
- **The admission gap disappears.** An imported closed `Check` is generic typing, which
  `instL` to count u preserves.
- **New invariant to record.** Generic validity of *conditional* judgments is not closed under
  universe instantiation (example: the 8.14.1 export at u := 0). No rule, boundary or future
  reuse scheme, S3 included, may instantiate a judgment's universe parameters or reinterpret
  them pointwise. Today `LInst` acts only on closed slot types and values, and the boundary does
  not instantiate.
- **Wording to adjust.** DESIGN.md:1960 says "one universe-parameter assignment"; it should say
  "one positional parameter interpretation". The g0 remark on keys under assignments, and the
  zeroing hazard in section 2, need the same change.
- **Honest exports.** These remain valid, since every K-derived fact is generically sound by the
  existing induction.

R1 is still worth recording as the fallback. It excludes vacuous judgment leaves outright, and so
protects against any future rule whose soundness argument inspects how a premise was derived. If
it is chosen, it should be built on R3's semantics (section 3 summary) rather than replace them.

## 6. Points for the owner and the parent

1. **Repair choice.** Choose among R3 (generic semantic predicate), repaired R1 (derivability
   over an address-keyed, judgment-eligible fragment) and R2 (pointwise predicate plus patches
   plus a uniformity theorem). I recommend R3. The difference is the order of the universe
   quantifier in 5.1, not the kernel rules.
2. **Update 8.14.1.** Record that the counterexample refutes the pointwise wording and that
   `eta-data` is a second instance. Under R3 both are vacuous. Under R1 both imports fail to be
   derivable; the 8.14.1 one is argued in section 1.
3. **rules.md text** (whichever repair is chosen):
   - add the data-branch lemma (section 2) for `proj-result-data` and `eta-data`;
   - restrict `instL` in the check-sort bullet to closed unconditional conclusions;
   - state the no-instantiation invariant for judgment boundaries.
4. **If R2 is chosen.**
   - Measure `positive(l) = 0` usage of the two rules before narrowing them.
   - Prove or refute closed-term uniformity, pointwise ⇒ generic, before any admission may
     consume an imported `Check`.
5. **Tests for the parent to consider** (negative, at source level):
   - the 8.14.1 import;
   - the `eta-data` import on `Nonempty.rec`;
   - two valid recursor cores at one address used on the two sides of a boundary. This must pass
     under R3, and under R1 only if the address-keyed system is adopted.

## Limits of this review

- All arguments are on paper. I did not reconstruct lean4lean proofs. The data-branch lemma rests
  on the unique-typing, injectivity and inductive-model obligations already listed as
  sorry-dependent in rules.md section 7.
- Lean's `check_constructors`, `infer_proj` and `to_cnstr_when_structure` were reasoned from the
  catalog's citations, not re-read at the pinned toolchain.
- I did not search for a closed pointwise-but-not-generic term beyond the sketch in section 4.
- I did not read the K AIRs or the refcheck code beyond confirming that `record_projection_sort`
  returns `normalizes_to_zero` (`crates/vlean-trace/src/emission/projection.rs`).
