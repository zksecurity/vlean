# G0 judgment-entry review: identifying locals by (fv-level, carried type) vs. an injective telescope

I read DESIGN.md §5.1, §5.2, §7.2, §8.4–8.7, §8.11 and the §8.14 draft, plus `docs/rules.md` §2–§4, §3.9 and §9.3, and `docs/hashing.md` §4.1. I did not build, edit, scan, commit or start any agents. §8.14 changed while I was reading: `FORMAT_PLACEHOLDER` was replaced by "Open terms and identity" and "Encoding". I reviewed both the design question I was given and that new text.

## Verdict

**Identifying a local by (fv-level, carried-type digest) is unsound as written.** The telescope the draft now uses is the right choice. It needs four tightenings (findings 1–4) and three clarifications (5–7) before G1 and G2 depend on it.

### Why content identity fails against the current calculus

`docs/rules.md` §4 reads a judgment by mapping each free-variable **id** to a **distinct entry** (rules.md:613). So two ids x and y with equal `(d, A)` are two different variables. If each local hashes as `H(FVAR, d, H(A))`:

- **The hazard case.** The producer derives `Red((λz.x) x, x)`. A consumer holding x and y can open the same core as `Red((λz.x) x, y)`.
  - Under the id reading this is false.
  - It also breaks the support invariant the consumer relies on, `support(T) ⊆ support(e)` (rules.md:648). Here support(y) = {y} is not a subset of {x}.
  - The draft's own must-reject test "split one exported variable across two local identifiers" would therefore be accepted. That is a contradiction inside the specification.
- **Could switching to a content-class reading rescue it?** I tried to falsify each rule family under "one entry per (d, A) class":

| Family | What I checked | Result |
|---|---|---|
| Typing (fvar, lam, pi, let, app, const, proj, literals) | Opening needs `d ≥ fvb`, which is a level test, so it is class-invariant. Closing (`Abs` by id plus `fvb ≤ d`) rejects any surviving copy. | Holds |
| Reduction (beta, delta, zeta, iota, K, struct-eta, quotient, Nat/String) | Syntactic; locals are atoms. | Holds |
| DefEq | Reflexivity is by id equality, which is stronger than class equality. No rule derives `DefEq(x, y)` for distinct ids except proof irrelevance or unit-like types, which are true under either reading. | Holds |
| Inductive admission | `Contains` (rules.md:314, used at 1724) and `[x = y]` are id tests. They are only used positively (`visible = 1` grants erasability), so under classes they lose completeness, not soundness. `h = fvar(_, …)` and `minor = fvar(_, …)` are later ordered by `LocalsAfter`. | Holds, but admission is out of scope anyway |
| Conditional facts (Infer, Red, DefEq) | Collapsing y into x can make an ill-typed antecedent well-typed, so the substitution lemma alone does **not** carry id-validity over to class-validity. You need a separate rule-by-rule argument that the rules are syntax-directed. | Plausible, but unproven |

I found no exploitable rule, but this route means rewriting §4, re-arguing every rule, and adding a permanent ban on negative id tests for locals in every future rule. The telescope keeps the obligation inside the boundary row and leaves §4 unchanged. I agree with the draft's choice.

### What the drafted telescope gets right

- **The hazard is rejected.** `Red((λz.x) x, x)` encodes as telescope `[x]`, L = `(λ.#0) #0`, R = `#0`. A consumer's y needs its own entry #1, so R changes and the digest mismatches.
- **Bound variables and positions cannot collide.** Tag 27 is a new tag, not the bound-variable tag. Had it been shared, `DefEq(λ. local0, λ. bvar0)` would hash like reflexivity.
- **Types use earlier positions automatically.** `fvb(A) ≤ d` forces a carried type to mention only strictly lower levels, never a tied entry.
- **Opening and closing are unaffected.** The fv-level `d` is hashed, so the consumer's `fvb` equals the producer's. Closing by id plus `fvb ≤ d` still rejects copies.

## Findings

**1. Important: "unused telescope entries are forbidden" has no enforcement mechanism, and the definition of validity depends on it.**
- The draft defines validity as holding for every well-formed realization of the whole telescope.
- An unused entry with an ill-formed type makes the core vacuous. The consumer then reads J over its own support only, which is a stronger claim than the core certifies.
- Lookup counts of at least one per entry do not prove an entry is reachable. The prover can add a stray scoped-digest row that consumes the entry.
- Pick one fix:
  - **(a)** Define validity over positions reachable from L and R, including transitively through carried types, and allow unused entries. An honest K export already proves the judgment on its own support, so this is the definition rank induction actually supplies. Nothing needs enforcing. **(Recommended.)**
  - **(b)** Make every scoped-digest row and every telescope-entry fact demanded with multiplicity at least one, consumed back up to the FACT root, so that every scoped row is reachable.
- Must-reject (under b) / must-accept (under a): an extra entry with type `nat_lit 5`, consumed only by a stray digest row.

**2. Important: injectivity at tied levels needs an explicit check.**
- Entries at different levels are automatically different ids, because `d` differs and so the nodes differ.
- Entries at the same level with the same carried type can name the **same** id. That is a merge, and the id→position lookup then becomes ambiguous.
- Suggested check: strictly increasing `(d, id)` along the telescope. This one adjacent comparison per entry also enforces the nondecreasing level order. The tie order stays fixed by the producer because d is hashed and order within a tie only has to match.
- Must-reject: one id at two tied positions with equal types. Must-accept: two distinct ids with equal `(d, A)` at two positions, read back as two variables.

**3. Important: each entry must bind the carried type of the very id it maps.**
- `EXPR_LOCAL i` hashes only the position, so the type enters only through `LOCAL_DECL`.
- The entry row must read the mapped id's node `(d, A)`, check that d equals the hashed d, and compute the scoped digest of that same `A`. Otherwise `Check(x, A)` can be imported for an x whose type is B.
- The draft's negative test "mutate a carried type" covers this. The G2 wording should name the field binding.

**4. Important: scoped digests must not be usable as closed-declaration digests.**
- Open terms reuse the ordinary tags, and for a closed subterm the open digest equals the normal one. Good for reuse.
- The closed-declaration Digest/ExprHash path must still require `fvb = 0`. For example, scope 0 in the message could mean "closed".
- Must-reject: admitting or importing a declaration whose type or value contains `EXPR_LOCAL`, hashed through a scoped row.

**5. Minor: the environment clause.**
- §5.1's "well-formed extensions preserving the referenced declarations and their kernel behavior" is vague.
- State instead the address closure of every reached constant and projection owner, including:
  - **whole blocks of reached members** — K-like reduction builds `Eq.refl`, which is in no operand;
  - the quotient package when it is reached;
  - the pinned primitive declarations of §8.10 used by the literal rules.
- Extensions are monotone because every fact is positive.

**6. Minor: the scope exclusion.**
- The "no boundary in a batch that admits an inductive block" rule is enough to take `Contains`, provisional block types and private nested copies out of scope.
- State whether quotient-package admission (rules.md §9.4) is also excluded.
- Must-reject: a provisional or private type reached only through a carried type or a projection owner.

**7. Minor: support inclusion.**
- "For Check, Infer and Red require every position reached from the second operand to be reached from the first" should be a **validity clause**, not a circuit check.
- At export it follows from K's existing rank-induction invariant. At import the consumer relies on the core's validity.
- Reachability is fixed by the content, so if a check is kept it only needs to run on one side.

## Checked and found adequate

- **Universe parameters:** positional, with one assignment for both operands and all local types, and no instantiation at the boundary.
- **LvlLeq:** n = 0, with the offsets carried in the FACT header.
- **Axiom bound:** a judgment never supplies a value. The admitting row walks the complete closed type and value, and a local's axiom attribute is `ax(A)`. "Never accept a judgment leaf as evidence of a constant's axiom bound" is correct, and so is the negative test for an empty axiom bound with an axiom in the proof.
- **Conditional typing:** rank-0 imports stay under the conditional-premise criterion of §8.7, and "no rule treats an imported conditional result as proof of its antecedent" is enough.
- **Kind confusion:** the ADDR_FACT (57) and INFO_FACT (73) tags keep judgment cores and declaration cores apart in both directions.
- **Let-bound locals:** absent (rules.md:2705). If they are ever added, the value must become part of the identity.

**Cost note:** scoped digests depend on the telescope. A subterm containing locals is hashed once per distinct telescope, whereas closed subterms reuse ordinary rows. The census charges hashing per boundary term, so the model roughly agrees. When G2 measures, count rows with locals separately.
