I checked commit `1636b92` against everything you listed. One finding needs fixing before G2: the telescope's injectivity check is required but never given a mechanism that can enforce it, and the most natural reading lets K export a false judgment. Everything else is a planning gap or a wording fix.

# Independent review of the G0 judgment entry specification (`1636b92`)

**Scope.** I read DESIGN §§5.1–5.3, 6.2, 7.1–7.8, 8.1–8.11, 8.14, 12, 14 #19, Appendix A (rows 56, 77, 82, 85, 90, 92–94), C and E, plus `docs/rules.md` §§4, 4.1, 5, 10 and 14.3, `docs/hashing.md` §§2, 3 and 4.1, ROADMAP G0–G5, and both census reports. I read the code only to check one claim: whether K and replay already force local ranks to be at least 1. Nothing was built, run, edited or committed. The negative tests below were worked out on paper against the draft.

**Verdict.** The design is sound in outline, apart from F1, which must be fixed before G2. Section 7 is untouched: the diff has no hunk in §7, so Link, Replace, Rearrange and §7.3 are unchanged, as you decided.

## Findings

**F1 — High (soundness gap in the spec; must be fixed before G2).** The position vector is never forced to be injective.
- **What the spec says.** DESIGN §8.14 requires "an injective correspondence". rules.md §10 suggests "a table unique on (occurrence, position) and on (occurrence, local id)".
- **Why that is not enough.** A LogUp table cannot be unique: nothing stops two rows from providing the same key. The vector array does make position → id a function, and that blocks the split test. Nothing stops one id from sitting at two positions.
- **Negative test (exporter side).** Under a binder, K honestly derives `Check(@Eq.refl Nat x, @Eq Nat x x) @r` with `x = fvar(d, Nat)`.
  - Export it with the vector `[x, x]`.
  - Both positions are reached, so the exact-support check passes.
  - The open-digest lookup for node `x` can return either position, and each parent row picks independently. So T can hash as `Eq Nat L0 L1`.
  - The exported core then claims that `Eq.refl p0 : p0 = p1` for distinct `p0, p1 : Nat`. That is false.
- **What this breaks.** §5.1 validity fails for an exported core, so the batch statement "valid imports imply valid exports" (§§8.11 and 5.3, layer 2) fails.
- **What I could not complete.** I could not carry this to a closed false declaration. The consumer must bind both positions to distinct ids at the same fv-level d, and `Abs` plus `fvb ≤ d` can never close two same-level variables. Every premise variable is in the conclusion or is the rule's fresh variable above d. So the end-to-end damage rests on a side argument nobody has stated. The stated layer-2 claim is broken either way.
- **Import side.** The vector `[z, z]` merges two exported positions into one local id. That is a substitution. It is sound for Check, and unclear for the conditional kinds. §8.14 forbids it anyway.
- **Minimal repair.**
  - Require (fv-level, local id) to increase strictly along the vector at each end. This costs one range-checked comparison per entry. Store ids are unique, so this gives injectivity and also enforces level order.
  - Provide the inverse map (occurrence, id) → position only from vector rows.
  - Replace "producer-chosen order within ties" with "id order within ties", and make the cutter keep the relative id order of same-level locals.
  - Name the exporter-side `[x, x]` negative test explicitly. The current list only has "split" and "merge".

**F2 — Low (planning).** Pruning cost at Init scale is not measured or planned.
- Rearrange needs one opening per retained item. J0 used 147,724 of its 262,144 rows for three items (§10.13).
- If a batch's export tree mixes judgment and declaration leaves, each declaration must be retained one by one.
- **Repair:** say that pieces export either only judgments or only declarations, so whole declaration batches can be retained as subtrees. Add a Rearrange item-count and fit measurement to the G3 and G4 records.

**F3 — Low (spec gap for G3).** The schemas for judgment entries are missing.
- The intermediate plan and manifest have no entry format for a judgment item. The §7.8 entry has name, address, info and axioms.
- A `{"batch":i}` token in the after shape would also carry any judgment leaves of that batch.
- **Repair:** define the mixed-batch item format, and forbid batch tokens in strict publications for batches that export judgments. Alternatively, defer this explicitly in Appendix E.

**F4 — Low (planning).** The new rules constrain how the planner can pack batches.
- A batch that admits any inductive block cannot also hold a judgment boundary, and S2 packs blocks into shared batches.
- An importing piece needs a rank-zero declaration import for every constant in the operands. A constant admitted in the same batch must therefore have been exported by an earlier batch.
- **Repair:** state both constraints in G3, and make G4's strict count use the repacked graph.

**F5 — Low (tests).** Some negative tests are missing from §8.14. Add:
- an operand with lbr > 0;
- LvlLeq with a nonempty telescope;
- kinds 1–4 with nonzero offsets;
- an entry header level that differs from the fvar's actual level;
- a vector out of level or id order (after F1).

**F6 — Low (documentation and decisions).**
- The judgment reading reaches §§7.2 and 7.4 only through the last sentence of §5.1. Assumption 7.4(c), which covers rows 77 and 83, now also covers tags 27, 57, 73 and 88–90.
- **Repair:** add a one-line pointer in §§7.2 and 7.4 (no rule change), and record the wider assumption in row 93 as a drafting choice awaiting your confirmation. Question 20's domain discussion should mention the new headers too.

**Nits.**
- G5 runs `cargo test -p vlean-refcheck … judgment_boundary`, but G1 does not require refcheck tests with that name.
- Row 56 is not marked superseded by row 92.
- The version line of `hashing.md` still reads "Version 3" with 81 cases. Label the G1 extension.
- "Bare slot digests" is not defined.
- The ban on re-exporting a rank-zero provider is a policy choice: re-export would be sound by itself. Label it as policy.
- §8.14's strict-publication step rebuilds the whole after root. Say that it is a publication audit and separate from the per-theorem check in §7.6.
- Exporting a judgment changes K's key, and row 82 allows one kernel key per tree. Say plainly that earlier S2 and S3 proofs do not compose with G2 trees.

## Claims checked and found correct

- **Encoding.** Kinds 1–5 and their offset rules agree across DESIGN, `hashing.md` and `rules.md` §14.3. The header domain 4+R² for tag 90 is right. Empty payloads absorb one ZERO block. ADDR_FACT, INFO_FACT and the empty AXSET are wrapped by the unchanged CORE and LEAF. Closed declaration digests are unchanged. Open digests are scoped per occurrence; this is functional once F1 is fixed.
- **Support and identity.** Exact support is needed, because an unused, ill-formed entry would make the export vacuous while the consumer reads the fact unconditionally. Support inclusion for Check, Infer and Red is needed for premise contexts such as `defeq-irrel`. The `(λz.x) x` example correctly rules out a key of just (level, type). Hashing d binds the levels at both ends. The mark traversal cannot cycle, because a child's id is always smaller than its parent's.
- **Ranks.** The rank-zero import base is sound. K enforces `0 < rank` on every ranked rule (`crates/vlean-circuit/src/rule.rs:67`), and replay does the same (`crates/vlean-refcheck/src/lib.rs:143`). So "every locally derived judgment has rank ≥ 1" is true today.
- **Slots and scope.** The rules for authenticated slots and projection owners hold. Recursor infos that differ at the same address are harmless, since validity is semantic. The batch-wide ban on judgment boundaries next to block admissions is sound and conservative.
- **Axioms.** Accounting stays syntactic and complete, because the admitting piece holds the full value. A judgment leaf is correctly never accepted as an axiom bound.
- **Composition.** Rank induction inside K, the Link, Replace and Rearrange tracing, and the "mutual assumptions from E" case all follow §7.4 without new rules. L needs no change, since it already opens CORE.
- **Publication.** Dropping judgment leaves by Rearrange is consistent with row 85's strict Init. The §7.8 policy grammar already cannot express judgment assumptions.
- **Evidence.** These match the reports:
  - 12/12 fit at U/4, with median overhead 1.95× (range 1.31–2.33×);
  - 10–100% of exported facts contain locals;
  - adding Inst cuts gives no extra fits;
  - 99.08% of Init and 99.44% of the Mathlib shard fit or split after retries, at κ = 1.5;
  - injEq has 221,112 rows;
  - G4's indices 22756, 26605 and 13263;
  - the 37,397 and 37,664 baselines.
- **One observation, not a defect.** In Init, Check and Infer cuts on the value's subterms were enough for every emitted unit that went over budget.
- **Plan.** G1–G5 follow row 92: focused tests, smaller budgets, and no full Init proof or long scan.
