# Independent review record: B5: end-to-end soundness review of link, joins and native checks

Reviewer: Claude Opus 5.5, started by the coordinator as a separate read-only agent with no access to the worker's conclusions. Commit reviewed: `368d125`. Date: 2026-11-19 to 2026-11-20. The text below is the reviewer's report, unedited. File and line references are to the reviewed commit.

---

I found no soundness break at 368d125. I found two assumption gaps and a few fragile points, listed below. Nothing was edited or built.

## (a) Soundness findings

None. For each of the eight questions:

1. **Induction of section 7.4, rule by rule. No problem.**
   - **Link: child statements and K's two digests.**
     - K's two digests are received at proof 0, AIR `IMPORTS_AIR`/`EXPORTS_AIR`, limbs 0–7, on the single live statement row (link `air.rs:189-217`).
     - The consistency lookup (0,0,0) at `air.rs:192-200` allows exactly one provision. The stock VerifierPvsAir provides one per valid row with multiplicity 1 (`continuations/.../verifier/air.rs:322-330`). So a second K proof cannot balance; its pre-hash and its PVs would also have no receiver.
   - **Link: imports.** The import stream is a single prefix: first row live with `acc=0`, then `next.live=item`, then `last item=0` (`air.rs:294-313`).
     - The end row receives End(before, imports) (`air.rs:331` against `234-238`). So every item row has context = V.
     - Each item row uses the same `core` in the fold step and in the leaf (`air.rs:314-327`), and sends exactly one Path (`air.rs:328-330`).
     - A Path terminal requires `current=context` (`air.rs:349-351`). So every fold occurrence is opened to V; none can be skipped or substituted.
   - **Link: exports.** Tree(0,n,exports,subtree) is sent on b (`air.rs:239-247`).
     - Leaves open the outer CORE and then the LEAF (`air.rs:440-453`). Branches use the canonical split, `m=2^e` with `m<n≤2m` (`air.rs:471-505`), and build both trees in step (`air.rs:506-533`).
     - Sizes are integer-bounded, so the tree is rooted at the statement row. The exports are exactly K's occurrences, given assumption (b).
   - **Link: anchor.** The anchor uses Double(k, d, d′, V, W) (`air.rs:269-279`). Append is d′ = P(P(H83,d),X) (`air.rs:250-263`); fill is d′ = X (`air.rs:264-268`).
   - **Link: the roots it exposes.** V and W are read directly as PVs (`air.rs:187-188`).
   - **Join: Replace and Rearrange.**
     - The child roots are the received AIR 1 limbs at proof 0 (always) and proof 1 (only on t) (join `air.rs:199-211`). The mode and the arity agree through the consistency lookups (`air.rs:212-220`) against KeyAir's one provision per row (`air.rs:173-181`).
     - t: V=A0 and Double(k,A1,B1,B0,W). u: Double(k,A0,B0,V,W). a: Item(0,U(nb),W,B0) (`air.rs:230-257`).
     - Item rows carry the target T=B0 through every branch. Each open row sends one Path; an empty row requires X=E. Sizes are m,q ≥ 1 and m+q ≤ 2^25 (`air.rs:286-310`).

2. **Key authentication from the root down to K. No problem.**
   - **Root.** It uses the locally generated VK chosen by (flag, depth) ∈ {(1,0),(2,1),(2,2)}. It checks AIR 3's actual cache against the child-layer pin, checks every set pair against its pin and every unset pair against zero, then verifies the STARK (`root.rs:175-222`). The pins come from `generate_keys` only (`lib.rs:158-186`).
   - **Child caches.** At every J or J0 edge, KeyAir receives the child's actual AIR 3 cache, selected as l·K + j·L + u·J0 + h·J (`air.rs:152-164`). It receives the child's pre-hash from the parent's PVs (`air.rs:165-172`). Inherited pairs are copied and unused pairs zeroed (`air.rs:141-151`).
   - **Pairs introduced by a layer.** These are the cache halves of L in J0, of J0 in J at depth 1, and of J in J at depth 2 over u-children. Each is free in its own proof but equals that proof's AIR 3 commitment. It is checked by the next row type up (j, u or h) or natively at the root.
   - **L's free PVs.** L's stock AIR 0 leaves its K cache and its L/J0/J pairs unconstrained (`verifier/air.rs:247-265` only constrain child columns). J0 zeroes c.L, c.J0 and c.J, and binds c.K.cache to L's actual AIR 3. L binds K's pre-hash (`verifier/air.rs:425-437`, with flag 0).
   - **L's pre-hash does not depend on K.** This is therefore harmless: K is fixed by the propagated K pair, and K's frame by L's pinned DAG.
   - **Mixed depths and mixed kinds.** Mixed u/h children share p.J0 and p.J.pre. Both children are verified under the parent's AIR 3 DAG. A shared child flag is enforced at `air.rs:124`.
   - **J's children.** They are verified under the J0 frame. `check_rebuild` makes this frame identical to J's own (`lib.rs:189-195`).

3. **Public-value plumbing. No problem.**
   - Each PV is sent twice with the transcript value (`recursion/.../pvs/air.rs:115-136`). One copy goes to the DAG's VarPublicValue node (`symbolic_expression/air.rs:352-361`), the other to vlean. A receive must match the sent value; a wrong count only makes the proof unprovable.
   - Required AIRs must be present (`proof_shape/air.rs:330-332`). The num-PV message is sent only for present AIRs.
   - K's PV layout is checked at `link/lib.rs:98-109`; the join's own layout at `join/lib.rs:106-120`.
   - The same child proof may fill both slots. That is allowed by section 5.3.

4. **Interaction-level checks in the custom AIRs. No problem.**
   - Every count is a boolean flag with weight one. Padding rows have zero counts.
   - Ranks: `byte(r−1)` on step rows and `r=0` on terminal rows (`air.rs:346-349`, `406-409`).
   - The exponent e is bounded by `byte(23−e)` together with the 32-row power table (`pow/air.rs:54-75`).
   - The only compress provider is the stock Poseidon2 AIR (`transcript/poseidon2.rs:84-93`).

5. **Hashing. No problem.**
   - Tags: CORE 81, LEAF 82, NODE 83, EMPTY 84, EXPORT_NODE 85, EXPORT_EMPTY 86 (`vlean-hash/lib.rs:87-92`). The native `leaf`, `node`, `empty`, `export_*` (`lib.rs:741-764`) match the AIR equations.
   - The link's zero-export case fixes both constants separately (`air.rs:228-233`).
   - The fold starts from Z in both K (`boundary.rs:18`) and L (`air.rs:302`).
   - I found no place where a digest of one type is accepted as another.

6. **Native side. No problem.**
   - Before-root evidence: E; or a postorder tree rebuilt from the user's own export (`root.rs:87-111`); or a prior E→P proof verified separately, with P taken from the final proof but checked by the prior proof's after root (`root.rs:112-121`).
   - The theorem leaf is built from the consumer's export and an allowlisted axiom set, and folded along a path of any length (`verify/lib.rs:81-117`).
   - `conditional` is set only for assumption trees that do not hash to E, and `verify` rejects those (`lib.rs:218-220, 265-266`).

## (b) Assumption gaps

1. **The interface contract of the stock verifier sub-circuit is not stated.** Section 5.3 assumes "correct in-circuit verification", and section 5.4 trusts the recursion circuit. The argument actually uses specific bus semantics:
   - required child AIRs are present and the PVs of absent AIRs are never sent;
   - every PV is sent exactly twice with its transcript value;
   - the CachedCommitBus message (air, cached index, global index) is the commitment the child's transcript observed (`proof_shape/air.rs:728-740`);
   - the PreHashBus message is the pre-hash the transcript observed (`proof_shape/air.rs:759-766`; observed natively at `proof_shape/mod.rs:161`);
   - consistency is one provision per valid row.

   I did not confirm in-circuit that `cached_commits[max_cached−1]` is bound to transcript positions 0–7. If it is not, the pre-hash halves pin nothing. Soundness would then rest on the frame plus the DAG alone, which still holds. The induction of section 10.11 should say which of the two it relies on.

2. **K's 100-bit level is assumed, not enforced.** Key generation for L, J0 and J refuses keys below 100 bits (`link/lib.rs:160-166`, `join/lib.rs:140-143`). K's bits are only reported (`vlean-circuit/examples/inventory.rs:17`; DESIGN line 1714). Sections 5.3 and 7.4 assume K's knowledge soundness but give no parameter bound. The verifier regenerates K and would accept a weaker one.

Questions 20, 22 (binding) and 23 remain open as stated. I did not assess them.

## (c) Robustness

- Join key generation allows `count_weight ≤ 1` on the custom AIRs (`join/lib.rs:131-136`); the link requires exactly 1 (`link/lib.rs:150-156`). Today the backend API gives weight 1 to every send and receive.
- `LinkProver::new` does not check L's own layout (PVs only at AIRs 0 and 1, cache only at AIR 3). Any mismatch only makes J0 unprovable.
- Exactly-once PV accounting depends on the stock DAG deduplicating VarPublicValue nodes. A violation affects completeness only.
- The import, tree and item indices `i` are not range-checked. They carry no soundness weight, but section 10.10 argues "cannot wrap" as if they did.
- The low-level `check_prehashed_opening` returns Ok on a conditional `AuthenticatedRoots`. A caller must inspect `basis()`.
- `generated_pins` caches the first partner key in a `OnceLock` (`join/lib.rs:268-277`). This relies on `JoinKey` having one private constructor.
- Native and in-circuit compress must be the same function (`vlean-hash/lib.rs:130-135` and the stock Poseidon2 AIR). Only end-to-end tests pin this.
- `root.rs:182` compares two values that both come from the same local keys, so the check is tautological. The real authentication is that the local VK is used.

## (d) Checklist, section 12 item 19

| Sentence | Status | Reference |
|---|---|---|
| Item 1, multiplicities | Satisfied | boolean counts; link `lib.rs:150-156` |
| Item 2, booleans | Satisfied | link `air.rs:189,222,248,289-294,340-342,400-402,439,470`; join `air.rs:107-110,193-196,282-285` |
| Item 3, optional AIRs / PV AIRs required | Satisfied | link `lib.rs:98-104,126-132`; join `lib.rs:94-115` |
| Item 4, well-foundedness | Satisfied | Path/Double ranks; Tree/Item sizes |
| Item 5, unique identifiers | Not applicable | no stores |
| Item 6, range before compare | Satisfied | `air.rs:471-486`; join `air.rs:286-292` |
| Item 10, hashing | Tags satisfied; binding not checkable | question 20 |
| Item 11, pinned keys | Satisfied | `root.rs:175-215`; KeyAir |
| Item 14, backend limits | Satisfied | link `lib.rs:139-157`; join `lib.rs:121-137` |
| Node tag on every opening and fold, leaf tag on every leaf | Satisfied | `air.rs:321-327,382-391,447-453,520-533`; join `air.rs:311-331`; `root.rs:142-153` |
| Same siblings and directions in both folds | Satisfied | `air.rs:417-420` |
| Outer CORE opening; leaves follow K's tree in order | Satisfied | `air.rs:440-446,474-505`, plus (b) |
| Exactly one opening per import, same core as the fold | Satisfied | `air.rs:303-331` |
| Roots from verified children; mode fixes arity | Satisfied | join `air.rs:199-221` |
| Rearrange item is E or has one opening | Satisfied | join `air.rs:299-310` |
| Path lengths range-checked | Satisfied | `air.rs:346,406` |
| Item 18 carry-overs (child indices, 66 limbs, caches, pairs, fixed point) | Satisfied | join `air.rs:111-172`; `lib.rs:170-195` |
| Saturating depth 0/1/2 | Satisfied | join `air.rs:118-123` |
| Long chain of joins accepted | Not checkable from code | needs the test run |
| Subjects/contexts/weakening checks | Not applicable | — |
| Fill form is not a soundness check | Satisfied | `air.rs:264-268` |
| Negative tests | Present by name, not read or run | `vlean-link/src/tests*`, `vlean-join/src/tests.rs` |

## (e) Not reviewed

- K's internal boundary binding beyond `boundary.rs`.
- Whether `export.rs` hashes match `docs/hashing.md` and K.
- The in-circuit binding of the pre-hash to the transcript.
- The GKR/LogUp internals of the sub-circuit and the trace-height checks in the native verifier.
- The tests: neither read in detail nor run.
- The cryptographic assessments of questions 20, 22 and 23.
