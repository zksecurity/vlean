# Formal verification

The nested arm of the admission rules is a public certificate
(`Spec/Rules/Families/NestedPublicRelaxedCertificate.lean`). The circuit
implements it as a port that follows the Lean rule case by case: one circuit
rule per Lean derivation rule and per case of each con-leche function the
premises use, except for the departures listed in `docs/rules.md` section 9.5;
865 rules in 18 families in `crates/vlean-circuit/src/rule/nested_public/`,
each with a comment naming the Lean or con-leche declaration and case it
implements (catalogue: `docs/rules.md` section 9.5 and `docs/nested-public/`,
with the bus contract in `docs/nested-public/contract.md`). The kernel-style
private pipeline is removed, so the circuit admits a nested block only through
these rules, and the theorem below covers such a block to the extent that they
mirror the Lean rule (a gap, below). The nested premises are in part equations
on pure functions of con-leche (its class reader, recursor type and rule
generators, large-elimination and K checks, firing data and positivity-walk
helpers), so the trusted meaning of the nested rule includes those functions.
The circuit computes them by the ported cases. Only the Rust mirror of those
functions, `crates/vlean-conleche`, which is also an executable checker of the
certificate, is compared with the real con-leche and with the Lean definitions
of the nested rule (`crates/vlean-conleche/tests/lean/Corpus.lean` and
`Nested.lean`; `regen.sh` there regenerates the fixtures locally, and CI
replays the committed ones). Twelve of the eighteen family test suites
(`crates/vlean-circuit/tests/kernel/tests/nested_public/np_*.rs`: `shift`,
`apps`, `occur`, `tele`, `level`, `header`, `walk`, `classes`, `generator`,
`recursor`, `iota`, `tables`) compare the circuit rules with that Rust mirror;
the other six (`view`, `infer`, `compare`, `select`, `apart`, `seal`) have
hand-built accepted and rejected rows, and those families meet the mirror's
checker only through the blocks the recorder emits. The circuit rules are not
themselves compared with Lean. All 48 nested blocks of
the eight test inputs, including `OptRose`, are recorded, replay in the
reference checker with nothing assumed and pass the constraint debugger.
`Lean.Syntax` passes too. The production kernel tests prove and verify
`ApLevels` (whose rows reach every nested AIR), `OptRose` and `Lean.Syntax`. The forged
traces of `forged_nested_traces_are_refused` (mutated certificates of `Rose`)
are refused.

The 46 distinct safe nested blocks of Lean 4.36.0's `Init`, `Std` and `Lean`
and Mathlib `v4.36.0` are all accepted by con-leche and by the rule's checker.
All 46 record, replay with nothing assumed and pass the constraint debugger.
The exports are too large to commit. To exercise a local export, run the ignored kernel test
`tests::nested::export_nested_blocks_full_path` with `VLEAN_EXPORT` set to
its path. Set `VLEAN_MEASURE_SHAPE=1` to print the padded cells, GKR leaves
and interaction slots of each block. Also set `VLEAN_MEASURE_RULES=1` for rule
counts and selector costs. For a production kernel proof, set `VLEAN_ONLY` to
the first type of the block and run the following with the same `VLEAN_EXPORT`.

```sh
RAYON_NUM_THREADS=5 cargo test --release -p vlean-plan --lib \
  exported_nested_block_verifies_with_the_production_kernel -- --ignored --nocapture
```

The previous key (`3948b9d87`) and the new key give the following measurements
on those exports. All 46 blocks have fewer rows and interaction slots. The
planner estimate fell for 44 and stayed the same for two. These estimates
precede the scheduler margin and can be lower than actual proving memory.

| Block | Rows before | Rows now | Estimated MiB before | Estimated MiB now | Measured peak MiB now |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Lean.Meta.Grind.Arith.Cutsat.EqCnstr` | 1,758,109 | 294,266 | 160,768 | 11,008 | 15,884 |
| `Lean.Compiler.LCNF.Alt` | 158,774 | 72,864 | 20,992 | 6,016 | 6,623 |
| `Lean.Doc.Block` | 81,520 | 34,801 | 11,008 | 6,016 | 6,051 |
| `Lean.Elab.Term.Do.Code` | 73,479 | 33,739 | 11,008 | 6,016 | 5,971 |
| `Lean.IR.Alt` | 50,204 | 26,023 | 11,008 | 3,520 | 3,337 |

On the export debugger path, `EqCnstr` uses 62,706,572 LogUp interaction slots
(previously 846,459,020), 86,309,162 padded cells and 2²⁶ GKR leaves.
The production preset charges at least 16 rows per active table compared
with four in the debugger. It counts 62,707,760 slots on the same number of
padded cells. The production kernel proved and verified all five blocks
above. Peak resident memory was measured in a separate process per block
with five Rayon threads.
The first `EqCnstr` run peaked at 14,469 MiB. The table uses the higher
reading from a repeat that also checked the planner cost against the full
trace in the same process. Each test checks the import chain and export
root. Earlier declarations are imports. These measurements exclude recursive
aggregation. The default CLI limits of 250,000 rows and 10,240 MiB are
still too low for `EqCnstr`. With sufficient budget, the scheduler reserves
17,408 MiB for this standalone shape, including its margin.

A block that Lean's kernel treats as nested, such as one with a field
`Ignores (VecLike E 0)` where
`def Ignores (_ : Type) := Nat`, can still be admitted as an ordinary family,
with a family recursor, through the erased-field case that the family rules
also have (`RecursiveFields.erased`).

The circuit is stricter than the nested rule in five places, which costs
completeness, not soundness: a block has at most 99 auxiliary recursors (the
rule's `auxNames` has no bound); every natural number in the certificate's
facts and every packed code is below 2^28; level-comparison offsets are below
2^20; positive equality is equality of store ids, so the recorder must intern
terms; every recursor type and rule right-hand side stays inside the block's
axiom set, the union over its former and constructor types. A rule that
instantiates a stored type also requires its level list to cover that
declaration's universe parameters; the Lean rule implies this through other
premises of the same certificate, so it refuses no certificate the rule
accepts. For the comparison of `Unit` with `optParam Unit ()` in `OptRose`,
`ScalarCompare` checks the stored wrapper and the stored type alias, requiring
a rigid alias body. This extends to either orientation and any monomorphic
type alias with that shape. The six shift shortcuts use the checked store
bounds and the con-leche equations in `Proof/Families/NestedShiftBounds.lean`.
The occurrence rules use `Proof/Families/NestedOccurrenceBounds.lean`.
`Proof/Families/NestedTelescopeRules.lean` and `NestedTelescope.lean` derive
one-pass closing, prefix abstraction, binder-order lookup and lambda-chain
inference from the original judgments. The proof-side checks build these lemmas
and check their axioms separately from the admission challenge. The correspondence
between the equations, the store fields and the Rust rules is checked by
inspection and tests.

## The claim

`fv/Spec/TermAdmission/Challenge.lean` states one theorem:

```lean
theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (ax : AxiomHypothesis V h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))
```

`Admitted Γ` is a history of declarations that the circuit's term rules
(`fv/Spec/Rules`) accept one after another: axioms, definitions, theorems,
opaque declarations, the quotient entries, inductive families and nested
blocks. The conclusion is con-leche's model statement for the translated
history, in every `V` satisfying con-leche's `SetTheory` interface (ZF⁻ with an
ω-chain of Grothendieck universes; neither con-leche nor this project
constructs an instance). Every admitted theorem's statement is inhabited and
every definition equals its value; theorems and opaque declarations contribute
only their types, and the model need not interpret inductive types as least
fixed points. A recursor rule holds where con-leche's reader produces its
equation (it is vacuous otherwise), read through Eq, so the recursor computes
when the history declares the prelude's Eq; `recursorWitness` exhibits rules
that are read and compute. `sorryAx` is not protected: an axiom with that name
still needs a choice, and a definition whose value mentions it is read only at
its type.

`ax` asks nothing when the only axioms are propext, Classical.choice and
Quot.sound at their exact types; for any other axiom it asks for a value of its
type in every model of the earlier declarations that agrees with the earlier
choices. That is stronger than consistency: after an opaque `o : Bool`, the
consistent axiom `o = true` has no value in the models where `o` is false. `accepted` says that con-leche's checker accepts the generated Lean
v4.36 prelude of Nat, Char and String declarations. It is a closed computation
that `fv/verify.py` evaluates with the compiled checker, not the kernel; if it
were false the theorem would say nothing.

Beside it: `soundnessStandard` (only standard axioms), `noFalseType`
(consistency in con-leche's sense) and six witnesses. Five are admitted
histories from the empty context on which `ax` holds: four have standard axioms
only and together use every admission arm, and the fifth chains two
nonstandard axioms. The library witness pins the exact Nat.div, Char, String
and String.ofList declarations, the history and the absence of axioms, but not
the proofs (a theorem's identity binds only its type). The sixth,
`recursorWitness`, exhibits recursor rules that are read and compute in every
model.

The [K proofs](Proof/K/README.md) connect the emitted rows to the
admission rules in the end-to-end game. A standalone batch can import
declarations and judgments at rank zero. The [schedule](Proof/K/Schedule.lean)
orders the producing batches, starting at the empty accumulator. The
[history proof](Proof/EndToEnd/ScheduledHistory.lean) interprets the imports
in that order. Distinct addresses receive distinct slots and internal
names, even when two batches independently declare the same unreserved
name. A final [permutation](Proof/EndToEnd/Selection/Rename.lean) recovers
the consumer's names on the selected history.

The updated `Inst` constructors in
`Spec/Rules/Substitution.lean` were inspected against `Rule::expr_substitution`
at `f434b2a86` in the circuit PR. The other non-nested rules were re-inspected
at `1c75dc83` by two independent audits per rule group. The nested port was
inspected against Lean family by family. These checks rely on manual inspection.
`fv/nested-rule-sources.json` pins
the mirrored Rust sources, the nested families among them with their dispatch,
bus contract, generated bus builders and rule schemas
(`docs/nested-public/<family>.json`), so that an edit fails `fv/verify.py`
until it is re-inspected. The separate
[K provenance check](Proof/K/Provenance.md) pins the full circuit and hash
source trees, the certificate schema, rule fields, nested schemas and lockfile.
Those pins identify the reviewed coefficient paths. They do not prove that a
Rust admission row implements its term-level rule. The premises marked `-- added:` in `fv/Spec`, added to the Rust by
[PR #66](https://github.com/zksecurity/vlean/pull/66), are enforced by the
circuit; the Challenge header lists where. The claim concerns term-level rules,
not circuit execution, hashing or batch verification.

## J0 circuit soundness

The [J0 proof](Proof/J0/Solution.lean) starts with an extracted witness for
the first join layer over link proofs. Its main results separate circuit
execution from the cryptographic argument.

* `verifier_lookups` validates the verifier's compression, range and power
  requests with arbitrary events on all other buses. This lets the verifier
  rely on these lookups before it establishes the child claims.
* `public_values` justifies canceling one of the two sends for each verified
  child value. The evaluator's read is a free witness value. Balance forces
  it to equal the supplied value since the application AIRs only read this bus.
* `circuit_sound` authenticates each child's key values, cache and pre-hash,
  derives a unary Replace, binary Replace or Rearrange of the actual child
  roots in proof-index order, and validates compression, range and power
  requests from the recursive verifier. Powers are in BabyBear, including at
  exponent 31.
* `soundness` says that if each authenticated child's statement holds, the
  parent preserves validity of all opened cores, or the execution log contains
  a compression output of zero or two distinct inputs with equal outputs.
  Starting from the empty root gives validity of every opening of the result.
  Use the complete log of one execution for the whole argument, including
  setup and the final opening. A later call can introduce a new opening.

The [witnesses](Proof/J0/Examples.lean) check all three modes on the
exported AIRs with synthetic logs. In `accepted_opening`, the before root
is empty, a particular core opens under the result and every opening yields
that same core. The verifier boundary requests both leaf compressions, the
byte 255 and both five-bit and power lookups at 31. These witnesses
demonstrate satisfiability of the modeled slice. They
make no claim that the omitted verifier generated those inputs.

Read [Join](Proof/J0/Reference/Join.lean) for the claim, [Boundary](Proof/J0/Reference/Boundary.lean)
for the extraction assumptions and [Expr](Spec/Swirl/Expr.lean) for the
interpreter. The [generated key export](Proof/J0/Reference/Generated.lean)
and the two local definitions above are inputs to the production challenge.
The readable row layouts, message matching rules and inductions are in
[Proof/J0](Proof/J0) and [Proof/Swirl](Proof/Swirl). The theorem and axiom
audit includes the four results above and the four witnesses. J0 has no
separate comparator challenge.

The interpreter checks shapes and height limits for all 45 AIRs. It evaluates
each constraint and signed interaction on the eight local traces.

| AIR | Obligation |
| --- | --- |
| 0, 1 | Check the key and dispatch the statement on the verified child inputs |
| 2 | Force the unused public value table's contribution to zero |
| 21, 40 | Enumerate 256 byte keys, 32 five-bit keys and their powers of two |
| 42, 43 | Fold two openings along one shared path, or a single opening |
| 44 | Reconstruct an item tree by induction on its byte-encoded size |

For each bus and full message the signed multiplicities sum to zero in
BabyBear. The number of emitted events is below the characteristic. Thus
a unit request must have a matching event with a nonzero count different
from one. The proof classifies possible sources of that event using the
exported registers and their selector constraints. This allows unrestricted
provider multiplicities on lookup tables. A path step requests the byte
`rank - 1`, so following a matched request strictly decreases the natural
rank. Item branches similarly have two strictly smaller positive sizes.

The consumer checks the J0 key, its link-key cache and the expected public
profile. The omitted recursive verifier supplies one or two child claims,
their cache and pre-hash, two sends per public value and one enabled
evaluator read per position. The verifier is responsible for enabling
that read for each present child. Its other enabled requests contribute one
event of count one per register and row. The messages can be arbitrary.
Poseidon compression providers must be supported by calls in the same log.
The bus carries raw outputs, so the log adds back the left input.
The NODE and EMPTY constants are setup slots tied to logged header calls.
The production constants instantiate these slots for the differential test.

The [exporter](../crates/vlean-join/examples/export_j0_vk.rs) checks the
production J0 pre-hash, the link key's cached commitment and pre-hash,
the register inventory on shared buses, the stock event bound, every public
variable in the link DAG and every use of the substituted setup constants.
All verification modes regenerate the file byte for byte and
[compare](CheckJ0.lean) accumulator headers, stack widths on 12
layouts and all constraint values, bus messages and signed counts on 91
frames with Rust. The accepting rows exercise all 136 interaction slots
that can be enabled. AIR 2 forces the remaining slot's count to zero.
Run `python3 fv/verify.py --proof-side` for the shared link checks and
the sandboxed theorem audit, including J0.

## Adaptive end-to-end soundness

[Production soundness](Proof/EndToEnd/Reference/Challenge.lean) gives a
**124-bit linear bound in the ideal permutation game after extraction**.
For every budget of $q$ distinct permutation pairs and every adaptive prover,

$$
\Pr[\text{accept a claim with no joint model}] \le \frac{q}{2^{124}}.
$$

The [proof](Proof/EndToEnd/Static/Validated.lean) also establishes that
the production system loads. The 124 bits describe the denominator of a
bound that scales with the query budget. For example, at $q=2^{60}$ the
linear bound gives $2^{-64}$, while the tighter sum below gives less than
$2^{-128}$. Neither bound includes concrete protocol errors.

The prover sees public setup, can query the sampled permutation in both
directions, and then outputs a claim, finite witness tree and opening
together. The claim includes the theorem, its statement dependencies and
a subset of the three canonical permissions. The consumer encodes that
exact claim after submission.

The game returns the accepted claim or `none` on any failure, including a
budget overrun. For each fixed set-theoretic universe `V`, the bound covers
the total probability of accepting **any** claim without a joint model in
`V`, even when the choice depends on oracle answers. The verifier never tests
model existence. The bound is per universe. It does not cover the union
over universes chosen after seeing the claim. The consumer encoding binds
opaque bodies, while `ConLeche.constantsOf` uses their headers for the joint model.
Permissions constrain the opening. The measured property is joint
satisfiability, so it does not separately certify which axioms a proof used.

* [Oracle](Spec/EndToEnd/Oracle.lean) defines the VCVio query interfaces.
  All phases share one uniform permutation in place of Poseidon2. Only the
  prover has inverse access and independent randomness. The compression bus
  carries the first eight raw output limbs. Application hashing adds the
  left input back in BabyBear.
* [RecursiveCircuit](Spec/Swirl/Recursive.lean) is the data interface for
  generated keys. Each export provides its own AIRs, lookup buses, optional
  child cache port and bound on omitted events. The ideal recursive verifier sends
  each child's public values on the parent's pvBus by slot, AIR and column.
* [Circuit](Spec/EndToEnd/Circuit.lean) supplies the oracle-backed providers
  and uses the mathematical [Swirl.Sat](Spec/Swirl/Expr.lean) predicate
  separately at each node. A recursive circuit must balance the child
  sends with its own reads.
* [Tree](Spec/EndToEnd/Tree.lean) specifies vlean's topology and key checks.
  K is a leaf, L verifies one K, J0 verifies one or two links, and J verifies
  one or two joins. A unary node sends only slot 0.
* [EndToEnd](Spec/EndToEnd.lean) checks the final join key, cache and public
  profile. It hashes the selected subset of permitted axioms, the theorem
  core and the leaf, then folds the opening path. The public roots must be
  EMPTY and the resulting digest.

**Which key was verified?** The prover supplies each aggregator's actual
cache commitment. Both children use that same cached constraint DAG. Within
the fixed child frame we assume the cache together with each child's
transcript pre-hash binds its key. A matching pair requires an extracted
witness under that key. For any other pair, `Tree.other` allows arbitrary
public values and cache data of the right shape. For example, a link with
the expected pre-hash can still report a substituted K cache. J0 receives
that actual cache separately from the advertised public profile. The AIRs
and native root check must rule out substitutions. The game assumes one net
PV send per limb even for an unknown key. A reduction using the actual
evaluator's read counts must authenticate caches from the root down before
relying on a pinned DAG. No binding or extraction error is included here.

**What is charged?** The [game](Spec/EndToEnd.lean) fixes $q$ before
sampling. It counts distinct permutation pairs across setup, prover, claim
encoding, all provider rows and the final opening. A query and its inverse
expose one pair together. A coarse upper bound adds the number of provider
rows across the tree and at most `10 + 2 * path.length` opening calls to
setup, prover and claim encoding costs.

**Why is there no tree budget?** The prover can submit any finite tree
without first querying the oracle. The verifier still checks every node.
If a join uses the same child twice, [`checkTree_replay`](Proof/EndToEnd/QueryBound.lean)
proves that checking the child again exposes no new pairs. Repeating this
pattern can double the number of leaf occurrences at each level, even
though only the new parents can add pairs. Acceptance still requires
every join to pass. The probability proof needs only the distinct pairs.
An efficient extractor for real proofs would still have to account for
shared subproofs, its own work and queries, and its total knowledge error.

**How does the linear bound follow?** With $N = 2013265921^8$ possible
digests, `production_sound_sum` gives the stronger bound

$$
\varepsilon(q) = \min\!\left(1,\sum_{i=0}^{\min(q,N^2)-1}
\frac{(i+1)N}{N^2-i}\right).
$$

After $i$ distinct pairs, a fresh query in either direction has $N^2-i$
possible answers. At most $(i+1)N$ give zero or a previous digest.
For $q \le N^2$, [QueryBound](Proof/EndToEnd/QueryBound.lean) bounds the
sum by $q(q+1)N / (2(N^2+1-q))$. For $q \le 2^{124}$ this is at most
$q / 2^{124}$. For larger budgets the linear bound follows from the cap
of one on probabilities. The sum counts every digest collision between
distinct pairs, even when it would never lead to acceptance of an invalid
claim.

The [selection proof](Proof/EndToEnd/Selection/Soundness.lean) gives this
bound for acceptance without a joint model under the static key checks.
[Validation](Proof/EndToEnd/Static/Validated.lean) proves the checks for
the exported production key.
The per-key soundness estimates and the composition of extraction errors
across the tree are separate from $\varepsilon(q)$.

### What Lean checks today

The general goal imports no generated key. [Production](Proof/EndToEnd/Reference/System.lean)
assembles the [K export](Proof/K/README.md), [L](Proof/L/Generated.lean),
[J0](Proof/J0/Encoding.lean) and [J](Proof/J/Generated.lean), together with
[oracle setup](Proof/EndToEnd/Reference/Recursive.lean) and the [consumer](Proof/EndToEnd/Encoder.lean).
A failure to decode the fixed key is a configuration error before sampling.

* [Reduction](Proof/EndToEnd/Reduction.lean) proves the adaptive probability
  bound for a zero or repeated digest. It charges every exposed pair and
  includes inverse queries, repeated queries and private coins.
* [Links](Proof/EndToEnd/Links.lean) composes the checked tree with the J,
  J0 and L circuit proofs. A successful opening in a good log comes from
  a K batch whose imports have earlier derivations in the same log.
  [Schedule](Proof/K/Schedule.lean) orders their producers so that each
  imported core occurs once, even when several branches use it.
* [TheoremRow](Proof/EndToEnd/TheoremRow.lean) proves the bound for an
  accepted claim missing a matching theorem row, given the listed static
  key checks. It traces the consumer's name and type digests to AIR 203,
  recovers the expression and level records, and identifies the providers
  and smaller ranks of both Check requests and each active Red and DefEq.
  [Name recovery](Proof/EndToEnd/Readback/Address.lean) identifies the name
  on that row with the submitted name, down to each text or numeric component.
* [Header recovery](Proof/EndToEnd/Readback/Checked.lean) reads the submitted
  name and type from AIR 203 using the consumer's universe parameter names.
  [Context](Proof/EndToEnd/Context.lean) shows that the consumer schedules
  exactly the reachable declarations, in dependency order. The
  [setup pin proof](Proof/EndToEnd/Readback/Pins.lean) recovers the 36
  reserved names from their declaration addresses and proves those
  addresses distinct in a good log.
* [Rank induction](Proof/K/Judgment/Induction.lean) interprets all 102
  provider registers for Check, Infer, Red and DefEq. It uses the earlier
  admission rules with data from the checked expression, level, array and
  literal stores. Its [batch theorem](Proof/K/Judgment/Batch.lean) still
  needs the declaration and primitive observations at the current cutoff.
* [History](Proof/K/History/Prefix.lean) orders ordinary declarations by
  rank and reuses an earlier declaration at the same address. The
  [installation proof](Proof/K/History/Installation.lean) handles all five
  package routes. For a nested block, the
  [certificate proof](Proof/K/Nested/Formation/Certificate.lean) derives
  the full certificate from a single request given the earlier declaration
  observations, the block's naming and freshness conditions, and the static
  checks. The [slot proof](Proof/K/Slot/FamilyIds.lean) identifies grouped
  declarations by address within each batch.
* [Axiom sets](Proof/K/AxiomSets/Support.lean) connect the theorem's type
  and proof to the permitted opening. A closed set of declarations containing
  those dependencies also covers projection owners by typing.
* [Model transfer](Proof/EndToEnd/ModelTransfer.lean) gives one model of
  the target and its entire context from a matching history. The
  [renaming](Proof/EndToEnd/Readback/Names.lean) extends the correspondence
  on visible addresses to all names, assuming agreement on equality and
  the names interpreted directly by the literal model.
* [Prelude](Proof/EndToEnd/Prelude.lean) proves that the 449 declarations
  for the bundled string prelude have a model. Lean checks each step of the
  pure con-leche checker, including the arithmetic results in the recorded
  tables. This supplies the model used by the admission proof without
  assuming acceptance by the cached checker. The original term-admission
  statement and its executable certificate check are unchanged.

[Selection](Proof/EndToEnd/Selection/Schedule.lean) constructs two histories
in schedule order. The first interprets all imports and declarations. The
second retains the declarations needed for the consumer's opening. When a
theorem has several proofs at one address, the second history can replay
the proof that meets the consumer's axiom bound. For nested blocks,
[bound roots](Proof/K/History/Groups.lean) identify one structure and
interface per source group. [Literal reads](Proof/EndToEnd/Selection/Nested.lean)
supply the primitive declarations needed when replaying the certificate.
[Dependency recovery](Proof/EndToEnd/Selection/Implicit.lean) locates every
reachable context declaration, including those required by literals.

[Solution](Proof/EndToEnd/Solution.lean) returns an optional pair. Its first
component is a system. The second proves that the production decoder
returns exactly this system and that it satisfies the sum bound
`Soundness`. The [static loader](Proof/EndToEnd/Static.lean)
uses the fields of the two check records to build the executable test
and its correctness proof. It runs before sampling and takes no claim,
witness or oracle as input. The system uses the original setup and verifier.

The theorem [`VLean.EndToEnd.production_sound`](Proof/EndToEnd/Static/Validated.lean)
has the following type in the `VLean.EndToEnd` namespace.

```lean
∃ sys, production = some sys ∧
  ∀ (V : Type u) [ConLeche.SetTheory V] (a : Prover) (q : Nat),
    letI : MeasurableSpace (Option Claim) := ⊤
    𝒟[game sys a q] {result | ∃ c, result = some c ∧ ¬ HasModel V c} ≤ (q : ℝ≥0∞) / 2 ^ 124
```

It applies `errorBound_linear` to `production_sound_sum`. The latter
discharges the premise of `production_of_validated` in three steps.

1. [Decoding](Proof/K/Load/Key.lean) proves that the 255 encoded AIRs
   decode to one explicit key. The proof splits the text at complete
   nodes and interactions, then composes the segment proofs.
2. [Indexing](Proof/K/Load/Index.lean) accounts for every interaction by
   bus. [Certification](Proof/EndToEnd/Static/Certify.lean) uses that
   index to check relevant interactions in small groups. It proves
   equivalence for the faster comparisons it uses. Equal hashes still
   require the full equality test.
3. [Validation](Proof/EndToEnd/Static/Validated.lean) combines the height
   and compression proofs with the 254 distinct Boolean checks in the
   admission and support records. This proves `StaticChecks.load.isSome = true`
   in the kernel. The proof uses the exported data directly and takes no
   validation result as an input.

### What the nested checks establish

The two changes in `02db6c89f` supply facts used by the production proof.
The following results isolate which facts are needed. Neither establishes
that a false claim was accepted by the previous circuit.

**Source groups.** For requests at one structural root,
[`Join.answers_iff`](Proof/K/Nested/Formation/SourceGroup/Join.lean)
characterizes when one group can answer them, given the member openings,
header and the history interpretation of typed slots. Requests for the
same position must agree on the interface. If any requested slot is
typed, all the requests must agree on the interface of its group.
The bound root gives that agreement directly.

There are two useful limits to this conclusion.
The [two-family example](Proof/K/Nested/Formation/SourceGroup/Witness.lean)
shows why the structural digest alone is insufficient in the abstract table
model. It supplies no accepted batch. Conversely,
[`ContextAddress.interface_eq`](Proof/EndToEnd/Readback/Match/Structural.lean)
proves that two formers in the same submitted context with the same
structural root already have the same interface. The first specification
fixes the first former's name, and the context table gives that name one
address. The proof does not put every batch lookup in the submitted context.

**Literal declarations.** The relevant question is which declarations
survive selection under the consumer's axiom allowance. In a projection
of an admitted history that already supports the literal, the
[retention criteria](Proof/EndToEnd/Selection/Nested/Retention.lean) are
exact. Natural literals require `Nat`. String literals require both
`String.ofList` and `Char.ofNat`. Their types and the ownership of
constructors account for the rest of the package.

[`replay_of_literal_rows`](Proof/EndToEnd/Selection/Nested/LiteralRows.lean)
proves the same nested replay obligation using one funding fact for natural
requests and two for string requests. The production rows check three and
seven respectively. An empty axiom set fits every allowance, so the checks
are sufficient. This reduction leaves the production inventory and ranked
type checks in place. It does not show how to obtain the retained names
from the previous rows, or that a different key passes the production checks.

### Export checks and assumptions

`python3 fv/verify.py --quick` regenerates all four keys, compares them byte
for byte and compares Rust and Lean evaluations on sample frames. It also
checks the root profile, setup replay, reviewed K inputs and static circuit
inventories. Run `python3 fv/check_k_provenance.py` separately to repeat the
three tagged K rebuilds. These comparisons cover the current pinned sources.
They do not establish correspondence for arbitrary oracle outputs. The
proof audit checks the types and axioms of `certifiedProduction`,
`StaticChecks.validated`, `production_sound` and `production_sound_sum`.
The executable loader also runs under `#guard` as a separate regression test.

The exporter checks the omitted verifier registers and child public-value
reads. The meaning of the omitted messages and their multiplicities still
depends on the pinned verifier implementation. L includes its consistency
AIR locally. J checks the frame and common application AIRs against J0.
The real protocol still needs an extraction argument and a justification
for the ideal permutation model inside all four circuits.

The game checks a single tree starting at the empty root and permits only
the three canonical axiom records. The Rust consumer also supports chaining
from a prior proof and user-supplied axiom lists. Those extensions are
outside the theorem.

The Lean consumer starts from a structured claim. The parser and metadata erased
when constructing a claim are outside this goal. For instance, the encoder
reconstructs inductive recursion metadata from the canonical records.
Changing an erased flag on the wire can change the address. No theorem
here establishes equivalence for all wire encodings.

An implementation rejecting every input satisfies soundness trivially.
`Nonvacuous` separately asks for a satisfiable request that can pass with
a nontrivial budget. This remains open for the production system.

### Checking the end-to-end challenge

The [challenge](Proof/EndToEnd/Reference/Challenge.lean) asks for one
theorem, `production_sound`. It fixes the production decoder, circuits,
setup and encoder independently of the
[solution](Proof/EndToEnd/Static/Validated.lean).
The [comparator configuration](challenges/end-to-end.json) leaves no definition
holes. The solution must prove that the decoder succeeds and that the resulting
system satisfies the linear bound. The proof uses the sharper sum bound
internally. The theorem audit checks `production_sound_sum` separately.

From the repository root, run the shared link checks and this comparator with

```sh
python3 fv/verify.py --challenge end-to-end
```

To run just the comparator from `fv/`, use
`lake comparator --config challenges/end-to-end.json`. Allow several
gigabytes of temporary space for the exports and substantial time for the
kernel replay. For development, `lake build Proof.EndToEnd.Static.Validated`
builds the proof alone.

## Trusted and untrusted

`fv/Spec` contains trusted definitions, including the admission rules,
translation, reserved records and general adaptive game. There are two
comparator challenges. [Term admission](challenges/term-admission.json)
has nine theorems under `Spec`. [End-to-end soundness](challenges/end-to-end.json)
has one theorem and also uses trusted sources under `fv/Proof`, including
the [production reference](Proof/EndToEnd/Reference), the structured encoder,
the J0 circuit definitions and [reference data](Proof/J0/Reference), the J and L exports, and
the K decoder, export, parameter slots and setup replay data. The import
checks in [verify.py](verify.py) enumerate these inputs and reject unexpected
dependencies, including imports of the solutions.

The remaining proof modules are untrusted and checked by the kernel.
The admission proof derives the headline from three tiered
model constructions and a proof that every admitted declaration lies in the
widest of their coverage fragments. Those fragments, the tiered theorems and
all other witnesses and controls (per-operation arithmetic and string
histories, family and nested witnesses, rejection controls) are ordinary
theorems in `fv/Proof`.

## Checks

    python3 fv/verify.py            # full check, the highest level of assurance
    python3 fv/verify.py --quick    # development and CI

Both check the trusted import closure and a static guard against file access,
compare the reserved records with the Lean reference exports and con-leche's
pins, regenerate `ReservedNatData.lean`, `ReservedStringData.lean` and the two
certificate data files from `tests/lean/*.ndjson` and compare them byte for
byte, and evaluate `StringCertificate.Accepted`. The full check then runs
`lake comparator` on the challenges and builds and axiom-checks the registered
proof-side theorems in the comparator's sandbox. The quick mode instead builds
`Spec` and `Proof`, compares each challenge theorem's elaborated statement with
the solution's, and checks that the solution's theorems and the registered
proof-side theorems depend only on propext, Quot.sound and Classical.choice.
The comparison of statements is not the comparator: it does not check the
definitions the statements use in an isolated environment, and there is no
kernel replay. CI runs the quick mode; the full check runs locally, at least
once on every change to the trusted text. The
Rust test `cli_hash_matches_all_reserved_pins` hashes the same exports against
the circuit's pin table.

GitHub Actions starts two independent builds with `--prebuild admission` and
`--prebuild witnesses`. One builds the term admission solution. The other
builds the certificate prelude and nested witnesses. These jobs only prepare
proof outputs and Lake traces for the same workflow run. The final job runs
the complete `--quick` check, including the Rust exports and a Lake build of
both libraries. Lake rebuilds missing or stale targets.

On GitHub Actions, `--quick` downloads the upstream Mathlib dependencies of
`Mathlib.MeasureTheory.Measure.ProbabilityMeasure` into a fresh directory.
The verifier checks a SHA-256 pin over the sorted archive names and contents
before unpacking. Missing or changed archives fail the job. CI caches only the
Lean toolchain across runs. CI builds dependencies in parallel and runs the final
key checks, recursive join examples and Rose literal witness one at a time
to limit peak memory. Local runs use Lake's usual build.

To review a new archive pin, use two clean checkouts of the pinned dependencies.
In `fv/` of the first, run
`CI=true lake build Mathlib.MeasureTheory.Measure.ProbabilityMeasure`.
Mathlib uses `CI` when checking tactic suggestions, which can affect `.ilean` files.
In the second, run the download and unpack steps from [verify.py](verify.py)
and confirm that `lake build --no-build Mathlib.MeasureTheory.Measure.ProbabilityMeasure`
succeeds. Compare each module's Lean, IR and C outputs byte for byte and
compare the `depHash` and `outputs` fields of the Lake traces. The archive
traces omit build logs.

Read the trusted text in this order: `Spec/Rules/Term.lean`,
`Environment.lean`, `JudgmentRules.lean`, `Judgments.lean`; then
`Spec/Rules/Families.lean` and `Spec/TermAdmission/PointDeclarations.lean`;
then `Spec/TermAdmission/Admitted.lean` with `Reserved.lean`; the nested arm in
`Spec/Rules/Families/NestedPublicRelaxedCertificate.lean` and the files it
imports (`NestedPublicData`, `NestedSources`, `NestedLiteral`,
`NestedPublicLayout`, `NestedPublicSites`, `NestedPublicWalk`,
`NestedPublicPositiveWalk`, `NestedPublicNormalization`,
`NestedPublicComparison`, `NestedPublicInference`, `NestedPublicReadings`,
`NestedPublicApartness`, `NestedPublicSelection`, `NestedPublicGenerator`,
`NestedPublicWalkedGenerator`, `NestedPublicStreamComparison`), with
`Spec/TermAdmission/ReservedAutoParam.lean`; then
`Spec/TermAdmission/Translation.lean`, `PublicAxioms.lean` and `Challenge.lean`.
