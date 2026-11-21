# G0 judgment-entry review: structural free-variable identity at `d03ec854`

## Scope and method

I reviewed commit `d03ec854091c321b56484da8bbfcd9d577c0c3ed` in the prepared worktree:

- DESIGN.md §5.1, §5.2, §7.2–7.4, §8.4, §8.5, §8.7 and §8.14
- docs/rules.md §1–§4 (including §3.5, §3.9 and §4.1), §6–§9.3, §10 and §14.3
- docs/hashing.md §2, §3, §4.1, §6 and §7
- ROADMAP G1–G5, Appendix A rows 91–94 and A.2 row 21

I also read the early review [g0-locals.md](docs/reports/reviews/g0-locals.md) and its dispositions, but I re-derived each argument myself. I read `crates/vlean-circuit/src/hash_witness.rs` and the `Bus::ExprHash` call sites to check one claim. I did not edit, build, run scans or delegate.

## Verdict

**I found no soundness defect in decision 94.** Reading `fvar(d,A)` as the variable keyed by d and the recursively represented A is consistent with the rule catalog. It also restores agreement with DESIGN §8.4 ("Distinct identifiers never stand for a claim that two objects differ"), which the old distinct-id reading of rules §4 contradicted.

I tried to falsify each argument below and could not. There is one issue G1 and G2 must handle (finding 1). The other findings are clarifications, gaps in the acceptance gates, and nits.

### Arguments I tried to falsify

**Opening.** Every rule that opens a binder takes d at least the fvb of all its subjects:

- check/infer-lam and check/infer-pi take `d ≥ fvb(e)`;
- defeq-lam, defeq-pi and defeq-eta take d at least the fvb of both sides;
- `open-tele-snoc` takes `d ≥ fvb(t), fvb(pi), fvb(p)`.

fvb counts carried types (`fvb(fvar(d,A)) = d+1` and `fvb(A) ≤ d`). So the new key (d, A) is absent from the old support no matter how ids are duplicated. Shared parameter locals in `OpenTele` are not fresh, but `LocalsAfter` puts them at strictly increasing levels.

**Closing.**

- `abs-hit` matches by id. Any copy left behind by `abs-keep` at level d or above, including one inside a carried type, makes the caller's `fvb ≤ d` check fail.
- `abs-skip` needs `fvb(e) ≤ d`, so it cannot jump over such a copy.
- `ClosePi`/`CloseLam` repeat the single-binder argument. Equal levels or reversed levels in `xs` fail the same check.
- Carried types of surviving variables cannot contain the closed variable, because their fvb is at most their own level, which is below d.
- So Abs plus the fvb check computes a structural function. An id match implies a structural match. A missed match only costs completeness.

**Semantic support.** I checked `support(T) ⊆ support(e)` rule by rule. None of these steps needs a typing antecedent:

- check/infer: fvar, sort, const, app, lam (with the fvb check), pi, let, check, proj, nat and string;
- red: beta, zeta, delta, app, trans, iota, proj and iota-eta;
- red-iota-k, which uses the support invariant of its own `Infer(major, ·)` premise;
- the Nat, String and quotient reductions, whose results are closed or built from subterms.

The invariant carries real weight: without it, `defeq-irrel` (`Infer(a,P)`, `Infer(P,S)`) could not be applied in the conclusion's context. Making it part of an imported fact's validity (§5.1) is therefore necessary, and K's rank induction supplies it at export.

**Conditional rules.** I agree with rules §4.1. Identifying variables is a substitution, and substitution does not carry over the antecedent of an Infer, Red or DefEq fact. Inverting the typing directly in the structurally realized context is the correct argument. I found no rule that concludes anything from two expression ids being *different*:

- `A != B` in the field form of `adm-direct` is guarded by `Occurs(A, block) = 0`.
- `entry-digest ≠ D` in `TemplateAbsent` compares structural digests.
- `Member` compares slots. §8.4 explains why a second slot for a block type gives a different address, so the address-level identity in decision 94 does not conflict with it.

**Contains/ClosePi.** The positive direction is sound: an id match implies the field is literally an index, so `erasable = 1` is justified. A false negative only makes `large = 0`, which costs completeness, never soundness.

The converse also holds, and more directly than the text says. `OpenTele`'s `Inst` returns `Get(s,·)`, the exact local id, and the constructor type is closed. So a variable among the result indices can only be the field's own id. The `ClosePi` argument in rules §4.1 is a valid second line of defence: hypotheses are closed first, then a duplicate at the field's level fails `fvb ≤ d`.

**Universe keys.** Keys are fixed before universe interpretation. This keeps `fvar(3, Sort u)` and `fvar(3, Sort v)` distinct under assignments that set u = v, and under check-sort's `VLevel.params` zeroing. No `LInst`/`LInstS` acts on open terms (`fvb = 0` is required).

**Mixed boundary, composition and domain separation.**

- Judgment and declaration cores are told apart by the info tag (73 vs 64–72), which K opens at every import kind, and by `ADDR_FACT` at judgment imports.
- One discriminator and one order are used for both the `H(87,n)` fold and the export tree.
- Providers are always absorbed, and exports need a provider at rank > 0.
- The argument that two pieces assuming each other's result cannot start from E is correct.

**Axiom accounting.** The admitting piece walks the complete closed value. Every `ax(c)` comes from a slot binding, and a judgment never supplies a term. Intermediate types contain only constants from the closure. The argument holds.

## Findings (most severe first)

### 1. Important for G1/G2: the "closed-term guard" on normal digests is implicit and disappears once tag 27 is hashed

**Where.**
- [hashing.md:318-319](docs/hashing.md:318) says "The declaration and block digest paths keep their closed-term guards."
- [rules.md:239-251](docs/rules.md:239) (§3.7): `Digest` has "no fvar occurs in e", and "H has no case for fvar".
- DESIGN §8.14 Encoding says "Declaration encodings remain closed."

**Defect.** The guard is enforced today only because no fvar hash row exists. [hash_witness.rs:608-609](crates/vlean-circuit/src/hash_witness.rs:608) returns "free variable has no expression digest". The `Bus::ExprHash` message is (expr, digest) with no fvb. Its consumers carry no closedness check of their own:

- the import/export bindings in `boundary.rs:182,192`;
- `rule/nested/expand.rs:123` (`H(abstracted)`/`H(matched)`);
- `rule/nested/group.rs:18`;
- `rule/nested/publish.rs` and `rule/nested/recursor.rs`.

If G2 adds the tag-27 row to the same bus, as "the same hash works for every copy" suggests, every one of these lookups becomes defined on open terms.

I found no exploit today. Downstream guards catch it:

- `adm-*` require `fvb(t) = fvb(v) = 0`.
- `LInst`/`LInstS` require `fvb = 0`, which defuses an open `ConstType` from an import row.
- `red-iota` requires `fvb(rhs) = 0`.
- `NestedCopy`'s `ClosePi` over the parameters rejects a leftover field variable.

But the guard would then rest on rule-by-rule accidents rather than on §3.7's side condition.

**Repair.** Pick one:

- **(a)** Put open digests on a separate bus (e.g. `OpenExprHash`). Bridge closed nodes with one `ExprHash` lookup at `fvb = 0`. All existing `ExprHash` consumers keep their meaning.
- **(b)** Add `fvb` to the `ExprHash` message and require `fvb = 0` at every existing consumer.

Either way:

- Change "keep their closed-term guards" to name where the guard is enforced.
- Extend the §8.14 negative test from "the closed declaration digest path" to: import type/value binding, export binding, `BlockHash`, the `REC_RULE` rhs, and nested template digests (`H(abstracted)`, `H(matched)`, `TemplateAbsent`).

### 2. Low: validity of a judgment over an ill-formed interpretation closure is unstated

**Where.** [DESIGN.md:211-226](DESIGN.md:211) (§5.1) and DESIGN §8.14 "Binding and scope".

**Defect.** §5.1 reads a judgment "in the common well-formed, address-interpreted environment". It does not say what holds when the closure is not well-formed: a referenced address names a declaration the theory rejects. Read vacuously, such a judgment is valid.

The consumer's batch implication then rests entirely on the consumer's own declaration imports. That covers slots reached through operands, since their address closure makes the import invalid. But §8.14 widens the closure to "whole blocks of reached members … and the pinned primitive interfaces actually used by rules even when absent from a result". The consumer does not import those. Under the vacuous reading, an ill-formed primitive used only inside the producer's derivation could make J vacuously valid while the consumer's theorem is invalid and all of the consumer's imports are valid.

**Repair.** State validity conjunctively: a judgment core is valid only if its interpretation closure is well-formed *and* the judgment holds there. The producer supplies this:

- its declaration imports cover every primitive a rule used;
- a valid member core implies its block is accepted.

The consumer's implication then needs no assumption about which parts of the closure it imported.

### 3. Low: §5.1 should pin DefEq and Red to the typed reading

**Where.** [DESIGN.md:216-218](DESIGN.md:216) says "`DefEq(a,b)` asserts conversion assuming both sides well-typed", and Red is "type-preserving reduction".

**Defect.** `red-iota-k` has no explicit type-equality premise. It relies on every `DefEq` provider preserving "equal well-typed terms have equal types" ([rules.md:1344-1346](docs/rules.md:1344)). A rank-zero `DefEq` import is a new provider. "Conversion" without a type is weaker than the reading that argument needs.

**Repair.** Say "Γ ⊢ a ≡ b : A for some A (lean4lean `IsDefEq`)" for DefEq. For Red say "Γ ⊢ e ≡ e' : A with e' : A". Cite rules §7.2's condition as the reason.

### 4. Low: the acceptance gates check only rejections; decision 94 needs required acceptances too

**Where.**
- [ROADMAP.md:262-269](ROADMAP.md:262) (G1: "replay rejects the local invalid certificates")
- [ROADMAP.md:270-277](ROADMAP.md:270) (G2: "AIR mutation tests reject …")
- DESIGN §8.14 negative tests: "duplicate ids … and duplicate type rows must pass"

**Defect.** Under decision 94 these acceptances are part of the specification, but no gate requires them. An implementation that kept an id-injective check, as in the superseded telescope design, would pass G1 and G2.

**Repair.** Add to the done criteria of both G1 and G2: replay and K accept these cases.
- A consumer opening that uses different local ids from the producer.
- Duplicate type rows.
- A same-level tie with distinct carried types, imported as two variables.
- Repeated occurrences of one variable.

### 5. Low: the new Contains converse claim has no regression test

**Where.** [rules.md:717-727](docs/rules.md:717) and DESIGN §8.14 ("Such a copy cannot reach a completed seal").

**Repair.** Add a hand-built family-ctor certificate: a single-constructor Prop family with a non-Prop field whose result-index row is a distinct id of the same `fvar(d,A)`.
- The seal must fail. It must not complete with `large = 0`.
- The deduplicated certificate must seal with `large = 1`.

Optionally note the stronger reason from the verdict: `Inst` returns exact local ids, so this certificate cannot arise from `OpenTele` at all.

### 6. Nit: Publication may keep subtrees that contain judgments

**Where.** [DESIGN.md:2027-2029](DESIGN.md:2027): "select the retained public declaration leaves or subtrees".

**Repair.** Say "judgment-free subtrees". The strict check already rejects a leftover judgment, so this only affects whether publication can complete.

### 7. Nit: "available before the boundary lookup" is ambiguous

**Where.** [DESIGN.md:1959-1960](DESIGN.md:1959).

**Defect.** It may mean an admission rank below the provider rank, or just that the admission exists in the batch. `defeq-const` derives `DefEq(const c us, const c vs)` with no `ConstType` premise, so a provider can mention a constant that is admitted at a higher rank. Under the rank reading that export is rejected, which costs completeness only.

**Repair.** Say which reading is meant. For example: "an admission row for that slot in this batch, at any rank". Validity holds either way, because the admitted declaration is a co-export of the same batch.

### 8. Nit: wording left over from the telescope draft

- [DESIGN.md:1946](DESIGN.md:1946): "One assignment covers both operands and their local types." Say "one universe-parameter assignment".
- [DESIGN.md:2013-2014](DESIGN.md:2013) (Cutting): "preserve local identity". Say "preserve each local's level and carried-type structure, and the within-piece id sharing that Abs needs to close a binder".
- [DESIGN.md:1916-1917](DESIGN.md:1916): "breaking ties arbitrarily". Say "for every order within ties", which states the universal reading that rules §4 already uses.

### 9. Nit: tag tables are incomplete

**Where.** [hashing.md:165-254](docs/hashing.md:165), the header-count/arity table and the first-block table.

**Defect.** Neither table has rows for 27, 57, 73 and 90. §4.1 gives their domains (R−1, 1, 1, 4+R²) and first blocks. §7.4(a) and question 20 refer to "the measured domains from K's constraints".

**Repair.** Add the four rows, and mention them in question 20.

### 10. Nit: rules §4's variable-creation sentence is too strong

**Where.** [rules.md:612-613](docs/rules.md:612): "Rules create a variable only for a binder whose domain is known … to be a type".

**Defect.** In admission, the motive, minor, major and hypothesis locals are created with no typing premise. Lean's construction justifies them. No judgment premise mentions them, so this is harmless.

**Repair.** Restrict the sentence to locals that occur in judgment facts, or note the admission exception.

### 11. Nit: Cutting's list of limits omits the block exclusion

**Where.** [DESIGN.md:2023-2024](DESIGN.md:2023).

**Defect.** The census already treats block admissions as unsplittable (coverage.md: "Block admission cannot be split by definition"), but §8.14's limits paragraph does not list it.

**Repair.** List "inductive block admissions (no boundary in their batch)" among the limits, so the G4 strict count classifies them the same way.

## Checked and found adequate

- **Encoding.** `hash(H(27,d); open-digest(A))` reads d and A from the operand's own row, recurses in strict child order, and is independent of ids. Closed terms keep their v3 digests. `EXPR_SELF` is excluded. Universes are positional. The FACT arity is fixed at 2, the kinds are restricted, and the offsets are carried in the header.
- **Binding and scope.** Every reached constant and projection owner, including those in carried types, needs a declaration import at rank zero on the import side. Bare slots, self references and private copies are excluded. The batch-wide block exclusion is enforced on shared data. Excluding quotient point admissions from it is justified.
- **Composition.** Link, Replace and Rearrange tracing is unchanged. Mutual assumption cannot start from E. L and J need no change.
- **Strict publication and native policy.** Both accept only declaration-tagged openings and reject judgments everywhere. Intermediate mixed roots are authenticated without trusting the publisher.
- **The remaining negative tests in §8.14.** They cover kind, operand and offset swaps, re-export of rank-zero facts, carried-type and level mutations, declaration/judgment opening substitution, provisional or private types, unauthenticated slots, a missing proof value, false empty axiom bounds, loose bound indices, a changed occurrence count, leftover judgments, and an assumed judgment in a recomputed base.
- **G3–G5.** They are consistent with §8.14.
