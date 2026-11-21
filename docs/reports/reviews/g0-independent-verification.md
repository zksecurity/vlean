# G0 verification: judgment entries (`3c49b83..f139d6a`)

Independent verifier, frozen checkout at `f139d6a`. I read the diff of DESIGN.md, docs/rules.md,
docs/hashing.md and ROADMAP.md, the touched DESIGN sections (5.1–5.3, 6, 7.1–7.6, 8.3–8.7,
8.11, 8.14, 11.4, 12, 14 q19/q20, Appendix A/A.2/C), rules.md §§1–10 and 14.3, hashing.md
§§1–4.1, both census reports, and `crates/vlean-circuit/src/store.rs` (`slot_air`) to check
one claim. I formed my view before reading `docs/reports/reviews/g0-*.md`. Nothing was built,
run or edited.

## Verdict

**Sound with required changes, but one statement is false as written.** Nothing the catalog
derives, and nothing reachable from E, produces a false conclusion. I found no derivation the
catalog accepts whose conclusion is false under decision 94, and no way to make Link, Rearrange
or the native verifier accept something unsound.

The judgment-validity predicate of §5.1, however, quantifies over numeric universe assignments.
Under that reading the specified implication "imports valid ⇒ exports valid" is false for an
arbitrary before root. The coordinator's `Nonempty` projection example (section X) refutes it;
I had flagged the quantifier as S1 but had not found a counterexample.

Two definitions in §5.1 must be fixed before G2 encodes them: the universe quantifier (S1, now
high) and the validity of a judgment, which currently depends on the derivation (S2). For the
repair I recommend R1, validity defined as derivability (section X). The other findings cover
the plan, completeness and wording.

## Soundness findings (required changes to the argument)

### S1. The universe quantifier in §5.1 (high, upgraded after the coordinator's counterexample)

This section describes the problem from the consumer's side. Section X gives the
counterexample: the numeric predicate is not preserved by `check-proj`, so the stated K
implication is false for an arbitrary before root.

**Location.** DESIGN §5.1, valid judgment core: "For every assignment to the positional universe
parameters …, the opened judgment holds". The same wording is in §8.14 Encoding ("One
universe-parameter assignment …").

**Problem.** If "assignment" means numerals, as in `LvlLeq`'s reading in rules §4 and lean4lean's
`VLevel.LE` (∀ ls : ℕ), then Check, Infer, Red and DefEq become families of closed-universe facts.
The consumer needs more than that. Its admission must derive `[] ⊢ v : t` at count `u`, with the
parameters left as universe variables. The rules §6 check-sort argument works the same way: it
chooses a count ≥ lpb and then uses `instL`. No cited lemma turns "holds under every numeric
assignment" into the parametric judgment. The producer proves the parametric statement anyway, so
the definition simply asks the producer for less than the consumer uses.

**Scenario.** A consumer imports `Check(e, T)` where T mentions `imax (param 0) (param 1)`.
Under the numeric reading the import only gives typing at each pair of naturals. The step
"admit v : t with u parameters" then has no justification.

**Smallest change.** In §5.1 read Check, Infer, Red and DefEq parametrically: "at every parameter
count U ≥ the fact's lpb (operands and carried types), with `param i` as the i-th universe variable,
as lean4lean judgments at U". By `instL` this also covers every well-formed level substitution.
Keep the numeric reading for LvlLeq only. Use the same word in §8.14 Encoding.

### S2. The validity of a judgment core depends on its derivation (medium–low)

**Location.** DESIGN §5.1: "the authenticated interfaces used to justify the fact (including blocks
and pinned primitives). An invalid declaration in that closure invalidates the judgment." §8.14
Binding and scope uses "the pinned primitive interfaces actually used by rules".

**Problem.** Sections 7.2 and 7.4 reason about "a triple failing §5.1" under a fixed
interpretation, so validity must be a property of the triple and the interpretation. "Interfaces
used to justify the fact" names something the core does not determine. Two derivations of the same
`DefEq("ab", String.ofList L)` can use different interfaces, for example a `List.cons` and
`Char.ofNat` that appear in no operand. A challenger therefore cannot say what "J is invalid"
means. The fix cannot simply be to drop those interfaces. A producer whose own imports are all
valid must still be able to establish J. A fixed list of every pinned primitive would also break
that: J would then assert the validity of primitives the producer never imported.

**Smallest change.** State it existentially. J is valid iff there is a finite set B of valid
declaration triples (its *basis*) such that every constant and projection owner reached through
the operands and their carried types is interpreted at its address, and that interpretation is
valid. In addition, the fact, with the support invariant, must hold in every well-formed
environment that contains B and the address closure of the operands, interpreted as in §5.2. The
producer's imports and earlier admissions are such a basis. If J is invalid, no valid basis
exists, so one of the producer's imports is invalid. That is exactly the step the 7.4 Link case
needs. Also replace "denotes its *authenticated* public declaration": that is a proof-system notion
inside a semantic definition. Say instead that it denotes the declaration interpreted at that
address, and that declaration is valid. The circuit-side authentication stays in §8.14 Binding. If R1 (section X.3) is adopted, it
subsumes this fix: the leaves of the derivation are the basis.

## Plan findings (gates that would not catch a wrong implementation)

### P1. Required tests are missing from §8.14 and the G1–G3 gates

Each item below protects a property the soundness argument uses.

1. **Rank ordering of export slots (G2, negative and positive).** Construct a provider at rank r
   whose operand mentions a slot admitted in the same batch at rank ≥ r, for example
   `DefEq(const c, const c)` from defeq-const, which needs no ConstType. Its export must be
   rejected. The same export with the admission below r must pass. The current list only has
   "an unauthenticated constant slot". In today's K every slot row already looks up `Imported`
   or `Admitted` (`store.rs` `slot_air`), so the rank comparison is the new check and needs its
   own test.
2. **Bridge path (G2).** Put the late-ranked or unauthenticated slot inside a *closed* subterm of
   an open operand, so that the `ExprHash → OpenExprHash` bridge is exercised. §8.14 says that
   reuse "still requires the public-slot checks … throughout the closed subtree". An implementation
   that bridges at the subtree root and skips the walk passes every listed test.
3. **Block exclusion on the export side and for nested blocks (G1/G2).** The list has "a block
   admission importing a judgment about its own type". Add a batch that admits a direct, a
   family and a nested block and *exports* a judgment unrelated to the block, and a batch that
   imports an unrelated judgment. All of these must be rejected, since the exclusion is batch-wide.
4. **Split cores equal unsplit cores (G3, positive).** For every declaration split in the
   e2e test, require byte-identical (address, info, axiom set) cores to the unsplit run. This one
   check catches lost axiom accounting, a missing value and a changed type. The native verifier's
   theorem check covers this only if the test supplies Lean's axiom list.
5. **Axiom inside an imported region (G3, positive).** Split a theorem so that a subterm using
   an axiom (propext, Quot.sound or Classical.choice) is checked wholly by an imported `Check`.
   The final core must still list the axiom. This is the positive counterpart of the "false empty
   axiom bound" negative.
6. **Kinds of declaration (G3/G4).** The census contains only theorems, and every Init unit over
   budget split on Check and Infer cuts of the value alone. The e2e suite should therefore force
   at least one universe-polymorphic declaration whose exported judgment mentions `param i`, one
   definition, and one cut on the statement (`Check(t, S)`). Otherwise Red, DefEq and LvlLeq
   boundaries and S1 are exercised only by hand-built fixtures.
7. **G1 wording.** "Replay rejects the local invalid certificates in section 8.14" mixes replay,
   AIR, Link and verifier cases. Name the replay subset explicitly.

### P2. Make the support invariant a replay check (low; hardening)

`support(R) ⊆ support(L)` for exported Check, Infer and Red carries real weight. Without it an
exported `Check(e, T)` with an extra ill-formed local in T is valid only vacuously, while the
consumer reads it unconditionally. K never checks it: it rests on the paper rank induction over
every rule. A wrong output-type construction in a future or buggy rule would leak this silently
across a boundary, whereas inside a batch the closed-admission checks would contain it. Have
`vlean-refcheck` verify the inclusion structurally at every judgment export, and add one G1 test.
It costs nothing in the circuit.

## Completeness and cost findings

- **C1. The census models less than the specification requires.** The cost model does not
  include the rank-zero declaration import required for every constant reached by an imported
  operand, nor slot-rank reordering. Section 8.14 already says "unit estimates before strict
  dependency closure". Add "and before slot authentication and rank ordering", and let G2/G3
  measure them.
- **C2. The cost of the bridge.** Closed reuse needs a slot check over the whole subtree, which may
  cancel most of the bridge's savings. G2 should record open-hash rows separately from closed
  ones.
- **C3. Optional premises with duplicate ids.** After an import, an optional `Red`/`DefEq` premise
  over structurally equal but differently numbered rows is not skipped. This costs completeness
  only. Section 8.14's cutter text covers Abs sharing but not hash-consing the consumer's
  rows. Say that pieces are hash-consed when they are renumbered.

## Wording and process findings

- **W1. Row 93.** "Drafting choice, awaiting confirmation" is attached only to the 7.4(c)
  extension. Several other G0 choices are not in Appendix A at all, or are not marked as awaiting
  confirmation:
  - the batch-wide exclusion of block admissions;
  - the rank-zero import requirement and the export rank ordering;
  - the policy of exporting only local positive-rank providers;
  - the tags 27, 57, 73 and 90 and the INFO_FACT and empty-AXSET convention;
  - the strict whole-after-root publication audit;
  - the consequence of the one-key policy for S2/S3 proofs.

  Move "awaiting confirmation" to the attribution cell and list these choices there.
- **W2. Row 94.** The quote ("multiple fvar(b, type) mean the same thing") supports identifying
  variables by (level, type). Three elements are the drafter's: "recursively represented", "throughout",
  and the decision to enforce nothing in K. Mark them as interpretation, or record that the owner
  confirmed them.
- **W3. Row 56.** Its title cell gained "(implementation hold superseded by row 92)". Row 92's
  quote supports this and the decision text is unchanged, so this is not a reopening. I note it
  only because a User row was edited.
- **W4. Question 20.** It says that arities, first blocks and domain counts are "specified in
  docs/hashing.md §4.1". The arity and first-block rows are in §3; §4.1 gives the domains in prose.
- **W5. rules.md §4.1** states its per-family bullets as facts. Say there, as the dispositions
  do, that this is a paper argument resting on the sorry-dependent lean4lean lemmas listed in
  rules §7 (A3 audit).
- **W6. Section 12.** Add the permanent rule constraints that decision 94 depends on:
  - every opening takes d ≥ fvb of *every* subject the conclusion relates;
  - no rule concludes anything from two expression ids being different (Contains is the documented
    exception, backed by the seal's ClosePi);
  - every Check, Infer and Red rule preserves support.

  Today only item 7 (binders) touches this. A future rule, for example a new two-sided Nat or
  eta rule that opens a binder against one side only, would break decision 94 silently.

## What I checked and found correct

**1. Structural reading, rule by rule** (rules §§3–9). For each family: is the §4.1 argument
real or only asserted, and does it hold?
- *Opening.* check/infer-lam and -pi take d ≥ fvb(e). defeq-lam, -pi and -eta take d ≥ fvb of
  both sides; for eta that is fvb(a) and fvb(f). I first tried `λz. g z z ≡ g y` with
  y = (d, A): it is blocked by eta's `d ≥ fvb(f)`. open-tele-snoc takes d ≥ fvb(t), fvb(pi),
  fvb(p). The new key is therefore always fresh for the related supports. *Argued, correct.*
- *Closing.* Abs plus the caller's fvb ≤ d removes every key at level ≥ d. An id hit implies a
  structural hit. Carried types of survivors cannot contain the closed level. ClosePi and
  CloseLam iterate this. *Argued, correct.*
- *Reuse of a level by an unused inner binder.* z = (d, A) inside a subterm with fvb ≤ d shares
  x's key, which is harmless: the inner facts never mention x, and z is closed before it leaks.
  Section 11.4's new sentence agrees. *Correct.*
- *Typing, reduction, defeq congruence, symmetry, irrelevance, struct-eta, unit-like,
  projections, ProjCursor, Nat, String and quotient.* These rules use positive id matches and
  structural lookups only. Optional premises skip on id equality, and the conditional rules invert
  in the realized context. *Mostly asserted, correct on inspection.*
- *Inductive admission.* LocalsAfter separates the binder classes by strictly increasing level.
  `Contains` is the only negative id test. A false negative only lowers `large`, and the minor's
  ClosePi rejects a duplicate field id anyway. Also, `Inst` returns exact ids and the constructor
  type is closed, so OpenTele cannot produce such a duplicate. `A != B` in adm-direct is on closed
  terms, guarded by Occurs. `TemplateAbsent` compares closed digests. Member and Occurs compare
  slots. *Argued, correct, and in any case excluded from judgment batches.*
- *Nested blocks and recursor construction.* Positive matches, closed digests and CloseLam/ClosePi
  with fvb checks. *Asserted, correct.*
- *Universe rules.* Ids are compared only positively, and keys are fixed before universe
  interpretation. LInst and LInstS require fvb = 0. *Correct.*
- *Support invariant.* It holds for every Check, Infer and Red rule, including red-iota-k (through
  the Infer and Red invariants of its premises), infer-proj and the literal rules.

**2. Judgment validity.** The typed DefEq reading and the typed preservation reading of Red are
right, including for red-iota-k. The conditional-premise discipline is unchanged. Differing infos
for one address are harmless, because each import is valid or invalid on its own and the fact is
semantic. Making the support invariant part of validity is necessary and sufficient.

**3. Boundary and composition.**
- K still states "imports valid ⇒ exports valid": rank-0 judgment assumptions are used only as
  premises, providers are always absorbed, exports need rank > 0, and today's K enforces
  0 < rank on rules.
- The 7.4 argument goes through as written once S2 is fixed.
- Mutual assumption cannot start from E.
- Kind confusion is impossible under binding. K opens the info tag at every declaration import
  (64–72 vs 73) and the ADDR_FACT preimage at every judgment import. L opens all three CORE
  absorptions and does not care about kind.
- §7.3 is byte-identical to `3c49b83` (equal SHA-256 of the extracted section).

**4. Axiom sets.** I tried a proof whose axiom-using subterm is covered by an imported `Check`, a
consumer that imports c with a different axiom set, definitions unfolded only inside the producer,
and string or Nat primitives absent from the operands. In every case `ax = ax(t) ∪ ax(v)` is
computed in the admitting piece over the full value, from slots that today's K forces to be
imported or admitted, so the split result equals the unsplit one. A too-small imported set is an
invalid import, which the reduction traces. I found no counterexample.

**5. Publication.** Forgetting is sound by the 7.4 Rearrange case. The strict audit recomputes
every leaf core from a declaration-tagged opening, so a leftover judgment requires a collision. A
recomputed P₀ admits only declaration triples. A proof E → P₀ that contains judgments is
unconditional, so its judgments are valid.

**6. Hashing.**
- Tags 27, 57, 73 and 90 were reserved in v3 and are used nowhere in `vlean-hash`; every circuit
  header goes through `hash::tag::*`.
- Headers and arities are consistent across DESIGN, hashing §3/§4.1 and rules §14.3. The domain
  4+R² for tag 90 is correct.
- `hash(H(27,d); open(A))` is injective in (d, structural A, recursively) under the §2 assumption.
  Like closed digests, it ignores only binder names, binder info and mdata.
- Closed digests are unchanged, since a closed term keeps its digest. Separation from bvar,
  EXPR_SELF and level digests follows from tag uniqueness and the kind field.

**7. Process.**
- §7.3 is unchanged.
- No User row is reopened; row 56 is only annotated (W3).
- Rows 73, 76 and 78–81 are untouched and row 85 is intact.
- Row 92's quotes support the decision.
- Rows 93 and 94: see W1 and W2.

**8. Evidence.** I checked the numbers quoted in §8.14 and question 19 against the census reports:
- 12/12 fit at U/4, with median 1.95× (range 1.31–2.33×);
- the open share of exported facts, which I recomputed from the U/4 column at about
  10.3%–100%, with 433950, 661350 and 516000 at 80–82%;
- "Inst gave no extra fits";
- 99.08% and 99.44% at κ = 1.5 after retries;
- deadlines dominate class D;
- injEq has 221,112 rows;
- the 37,397, 37,664 and 59,979 figures.

The labels "modeled", "estimate" and "before strict closure" are present where needed.
Statements that are argued rather than proved are marked as such, except rules §4.1 (W5).

**9. Plan.** G1–G5 respect the owner's testing rule: only focused indices and reduced budgets, and
`--count-strict` runs on saved graphs, not on a scan. Apart from P1, they contain the positive
fixtures for decision 94, the Prop-family seal pair, rejection at every closed hash use site,
mixed boundaries, strict and conditional publication negatives, and resumption.

## What I could not check

- Whether lean4lean, without the sorry-dependent lemmas, supports the paper arguments in rules
  §4.1. This is pre-existing and still open (A3 audit).
- Any real split proof, padded cost, memory or recursion fit. None exists yet (G2–G4).
- The census drivers and raw data. I did not rerun them; I checked the archived reports only.
- Concrete Poseidon2 binding for the new headers, which remains an assumption under 7.4(c).
- Whether the numeric reading could be rescued by some lemma: settled. Section X shows that it
  cannot.
- The Lean v4.36.0 kernel rejection quoted in section X, which I did not run. The catalog's own
  projection mode rule reaches the same verdict at u = 0.

## X. Coordinator addition: the `Nonempty` projection counterexample

I had found the quantifier problem as S1, but only from the consumer's side: the numeric reading
is too weak to support what the consumer does with an import. I had not found that the rules
fail to preserve the numeric predicate, and I wrongly wrote "no counterexample". The example
below is stronger than my S1, and it is correct.

### X.1 Is it a refutation? Is the premise derivable?

**It correctly refutes the specified implication.**

The objects:
- F(u) = `Nonempty.{1} (Sort u)` is well-typed only at u = 0, where its type is `Prop`.
- `Infer(F(u), Sort u)` is closed, so the support and environment clauses are trivial.
- Under §5.1's literal reading ("for every assignment") it is valid: at u = 0 the stated type is
  `Sort 0`, and at u ≥ 1 the antecedent fails.

The derivation from that import, against the catalog at `f139d6a`:
1. `check-fvar` gives `Check(x, F(u))` for x = `fvar(0, F(u))`.
2. `check-proj` takes `family` = F(u) and `IndData(Nonempty) = (1,0,1,0)`.
   - Its constructor `Nonempty.intro` has `LInst` at `[1]`, giving `Π (α : Sort 1) (val : α), Nonempty α`.
   - `proj-result-data` consumes the imported `Infer(family, Sort u)`. Here `zero(param u) = 0`,
     so the proof mode is skipped.
   - `proj-cursor-param` instantiates α := `Sort u`, and the cursor is `pi (Sort u) _`.
3. The conclusion is `Check(proj(Nonempty,0,x), Sort u)`.

At u = 0, where the context `x : Nonempty Prop` is well formed, this is false. The mode rule
(`proj-result-proof` requires the field's sort to be zero, and `Prop : Sort 1` is not) rejects
it, as does the kernel.

It is also exploitable, not just false. The derivation can apply `red-proj` to
`⟨True⟩, ⟨False⟩ : Nonempty Prop`, which proof irrelevance makes definitionally equal. That
yields `True ≡ False`.

**The offending premise is not derivable, in one batch or from E.**
- The subject is an application, so only `infer-app` and `infer-check` can conclude an `Infer`
  about it.
- `infer-app` must take `Infer(const Nonempty [1], Π (α : Sort 1), Prop)` from
  `infer-const`/`check-const`. That pi has no head redex, so `Red(F, P)` leaves `P = F` and the
  output is `Prop`.
- `infer-check` needs `Check(F(u), T)`. That needs `DefEq(Sort (succ u), Sort 1)`, hence
  `LvlLeq(succ u, 0, succ zero, 0)`. Every derivation ends at `leq-param`/`leq-zero` with offset
  2 ≤ 1 or at a `succ u ≤ 0` split, so it is not derivable.
- So the only derivable fact is `Infer(F(u), Prop)`. With it, `zero(0) = 1` selects
  `proj-result-proof`, which fails on the field.
- Exports require local positive-rank providers, so every judgment in an E-rooted tree is
  derivable. The entry therefore cannot arise from E.

**I found no derivable false conclusion without the premise.** In a context where `x : family`
is well formed, `family` is a type, so a *derived* `Infer(family, Sort l)` gives `l ≈ l₀`,
where l₀ is the inductive's sort. This uses the catalog's own unique-typing and sort-injectivity
assumptions (the existing `sorryAx` dependencies, A3 audit).

`zero` is complete for ≈ 0. The proof is by induction on the level:
- `zero` is ≈ 0;
- `succ` and `param` are not ≈ 0;
- `max a b ≈ 0` iff both a and b are;
- `imax a b ≈ 0` iff `b ≈ 0`, because at any assignment with b ≠ 0, `imax a b ≥ b`.

So `zero(l) = zero(l₀)`. The mode is the kernel's, and no unsplit derivation projects data out of
a proof.

**The parametric reading defeats the example.** My S1 fix reads facts as lean4lean judgments at
every count U ≥ lpb, with `param u` as a universe variable. In that reading:
- the import `Infer(F(u), Sort u)` is still valid, but only vacuously, because F(u) is ill-typed
  for u a variable;
- `Check(x, F(u))` and the conclusion are vacuous too, because no well-formed context has
  `x : F(u)`;
- leaving that vacuous context requires closing x, and `check-lam` then needs `Check(F(u), S)`,
  which is neither derivable nor parametrically true.

So the root cause is mixing per-assignment truth of a premise with a syntactic test (`zero(l) = 0`)
whose meaning quantifies over all assignments.

### X.2 Other rules with the same pattern

Under the **numeric** reading, the dangerous rules apply a *negative* syntactic test ("not Prop"
or "possibly nonzero") to the output of a conditional premise:
- `proj-result-data`, and the `prop = 0` cursor path it selects (`proj-cursor-field` without the
  `lbr(body) = 0` restriction): the example above.
- `eta-data` (`zero(l) = 0`), then `eta-major`, then `red-iota-eta`. An imported
  `Infer(family, Sort u)` for a family that is a Prop at u = 0 licenses a structure-eta iota step.
  The reduct contains data projections of a proof, so `Red`'s preservation claim fails at u = 0.

Positive tests do not have the problem, because each already quantifies over every assignment:
`zero(l) = 1`, `LvlLeq(l, zero)` in `defeq-irrel` and `adm-thm`, `LPos`/`positive`, and `LZero`.
The other rules I examined (infer-only rules, `defeq-unit`, `defeq-struct`, `red-iota`,
`red-iota-k`, `red-proj`, the literal rules, `defeq-eta`, `check-app`) only use outputs up to
≡. The tests on outputs in admission rules (`FamilyFields`' `zero(field_level)`,
`large = positive(l)`, `has_k`, the result sort from `Red`) also have the pattern. No judgment
boundary is allowed in a block batch, though, so they cannot see an import.

Under the **parametric** reading I found no rule that is sound for derived premises but unsound for
arbitrary true ones, given two facts:
- `zero` is complete for ≈ 0 (above);
- `positive` is complete for "≥ 1 under every assignment". Levels are monotone in every parameter,
  so this reduces to the all-zero assignment.

**Does the written argument hold for unsplit derivations?** Yes, but it silently needs three
invariants of derived facts:
1. **Parametricity.** The check-sort paragraph in rules §6 already reads derivations at a count
   ≥ lpb. Rules §6.2's "zero(l) = 1, the kernel's is_prop up to normalization", and the same step
   in eta-data, need the completeness lemma above, and that lemma is not written down.
2. **Typed DefEq**, which red-iota-k states as a property of every `DefEq` provider.
3. **Support inclusion** for Check, Infer and Red.

§5.1 currently folds in only 2 and 3, and states universes numerically, so it omits 1. The
invariant on derived facts that the argument needs is: *every derived Check, Infer, Red or DefEq
fact holds as a lean4lean judgment at every parameter count U ≥ its lpb, with parameters as
universe variables, in every well-formed realization of its structural support. Check, Infer and
Red preserve support. DefEq relates terms at one common type.*

### X.3 The two repairs

**R2 (keep the semantic predicate, repair the rules).** With S1's parametric reading, R2 needs
no rule repair that I can find, only the completeness lemma in rules §6.2 and §8. It is fragile,
though. Every present and future rule must be shown sound for *arbitrary* true premises, not just
derived ones. Each derived invariant has to be discovered and added to §5.1 by hand: support
inclusion, then typed DefEq, and now parametricity were each found late. The example shows how
easily one is missed.

**R1 (validity is derivability).** I tried to break it on each point raised:

- **Gluing is not automatic.** The producer's conclusion lives over its own store and slots, and
  the consumer's operand over another. The two openings agree only under binding. Gluing needs a
  *junction lemma*: a derived fact about L is semantically true about any L′ with the same opening,
  that is, the same structure (decision 94) and the same constant addresses. Store ids and slot ids
  play no part.
  - *Hash-consing the two stores into one does not suffice.* In judgment batches every rule's use of
    ids is positive, and that survives merging structurally equal expression and level nodes.
    `Contains`, `[x = y]` and `A != B` are not monotone, but they occur only in block admissions,
    which judgment batches exclude.
  - *Merging slots can be impossible.* The producer and consumer may import the same address with
    different but valid infos or axiom sets. So the junction must be stated semantically,
    identifying constants by address with each interface valid on its own terms. It is short and
    uses only decision 94 plus §5.1 item 2. R1 therefore still needs the structural reading, but
    only at junctions and only for derived facts.
- **Single-batch state.** No problem. Point-admission intervals stay disjoint if the consumer's
  ranks are shifted above the producer's. Staged intervals, provisional types and BlockDone cannot
  occur in judgment batches.
- **Rank arithmetic and bit width.** No problem. The catalog argument uses ranks only for
  well-foundedness, so define R1 over abstract well-founded derivations, not K traces.
  Well-foundedness across pieces comes from tracing each import to an earlier export on the path
  from E; cycles cannot start there.
- **Universe parameter lists.** No problem. Parameters are positional and already global across a
  batch, and the catalog reads a derivation at one count large enough for all its premises.
- **Memoisation and duplicate providers.** No problem: decision 54.
- **Admissions inside a producer piece.** These are rules of the derivation. A declaration that the
  consumer imports from the tree is a leaf, valid by its own trace.
- **The support invariant, typed DefEq, parametricity, the closure or basis (my S2), and the
  "authenticated" wording** all become automatic, because the derivation's leaves *are* the basis.
- **What R1 asserts.** It does not weaken what a published, judgment-free root asserts. The final
  claim concerns declaration triples, and their §5.1 meaning is unchanged. A declaration admitted
  over imported judgments is valid because substituting their derivations, joined by the junction
  lemma, gives one derivation from valid declaration leaves. The existing catalog argument (read
  parametrically) applies to it.
  - Under R1 a judgment assumption at an arbitrary P is a stronger assumption: derivability rather
    than truth. The conditional statement is therefore weaker. The native policy never accepts
    judgment assumptions, so nothing published changes.
- **R1 ties the meaning of an entry to the pinned catalog.** Decision 82's one-K-key-per-tree rule
  already makes this well defined. A catalog change makes old judgment entries meaningless, which
  is acceptable because they are temporary and pruned.

**Recommendation: R1**, written as follows. A judgment core is valid iff, in the common
interpretation, its opening has a finite well-founded catalog derivation. Its rank-0 leaves are
constant facts of valid declaration triples. It may cross store boundaries only at junctions
whose two openings are equal.

Keep a short semantic corollary for the consumer's soundness argument: valid entries satisfy the
invariant of X.2. Also fix S1 in rules §4 and §6 regardless, because the catalog's own argument
for unsplit derivations is parametric and should say so, with the completeness lemma for `zero`.

R1 needs no circuit change and no rule repair. R2 leaves every future rule open to the same kind of
missed invariant.

**Tests to add for G1/G2.** Use the example as an import fixture. Exercise it in replay or a
hand-built conditional K proof, since it cannot be produced from E. The expected result is that
the conditional proof *succeeds*, which documents that rank-0 imports are assumptions. Also add
a regression showing that the honest `Infer(F(u), Prop)` sends `check-proj` to the proof mode,
which rejects it.
