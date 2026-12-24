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

Gaps to the circuit: imports; the restrictions of the nested port (above);
and the Lean rules mirror the Rust by inspection, with no mechanical link
between the Lean rule text and the circuit rows. `Admitted` starts
from the empty context and has no import step, while the circuit installs
imported declarations at rank 0 without re-running any admission premise
(`crates/vlean-circuit/src/boundary.rs`: `import_opening` for their types,
values, addresses and inductive data, `recursor_chain` for their recursor
rules) and, in judgment mode, provides imported Check, Infer, Red, DefEq and
Leq facts with no derivation (`judgment.rs`, `judgment-import-*`), which point
and quotient admission can read; an imported Leq fact may carry nonzero
offsets (`judgment-import-5`), which no local level rule concludes. Only family
admission, nested admission (`np-seal-adm`) and admitted inductive, constructor
and recursor slots require the other mode; imported ones are allowed in
judgment mode. `Admitted` also requires every new name to differ from every
earlier one in the whole history (`NewNames`), while the circuit checks name
freshness only within one proof (`public-slot-names`, over its admitted and
imported public slots): two proofs that do not import each other can admit the
same unreserved name. So the theorem covers one proof's admissions; it covers
a history built from several proofs only when every imported declaration and
judgment (and every imported Leq fact, with zero offsets) was itself derived
by these rules in an earlier proof, the proofs are matched by `vlean-link` and
combined by `vlean-join`, and the combined history has globally fresh names.
That composition is neither stated nor proved. The updated `Inst` constructors in
`Spec/Rules/Substitution.lean` were inspected against `Rule::expr_substitution`
at `f434b2a86` in the circuit PR. The other non-nested rules were re-inspected
at `1c75dc83` by two independent audits per rule group. The nested port was
inspected against Lean family by family. These checks rely on manual inspection.
`fv/nested-rule-sources.json` pins
the mirrored Rust sources, the nested families among them with their dispatch,
bus contract, generated bus builders and rule schemas
(`docs/nested-public/<family>.json`), so that an edit fails `fv/verify.py`
until it is re-inspected. Other files that shape what the circuit accepts are
not pinned, and a change to one does not fail `fv/verify.py`:
`docs/rule-fields.json` and `crates/vlean-cert/src/schema.rs` (the fields,
rank and kind of every other rule, from which the circuit builds each rule's
store lookups, range checks and rank check); `crates/vlean-circuit/src/air.rs`
(the constraint builders and the `Bus` enum, whose generated nested region the
bus contract test compares with `contract.tsv`); `crates/vlean-circuit/src/lib.rs`
(which leaves reference-only rules out of the key); `literal.rs` and `hash_air.rs`
in `crates/vlean-circuit/src` (literal support, the digest AIRs and
`block-spec-prefix`, which the nested arm reads); and
`crates/vlean-hash/src/quotient.rs` (the quotient templates). None of these
was pinned before the nested port either. The premises marked `-- added:` in `fv/Spec`, added to the Rust by
[PR #66](https://github.com/zksecurity/vlean/pull/66), are enforced by the
circuit; the Challenge header lists where. The claim concerns term-level rules,
not circuit execution, hashing or batch verification.

## J0 circuit soundness

The [J0 challenge](Spec/J0/Challenge.lean) starts with an extracted witness for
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

Read [Join](Spec/J0/Join.lean) for the claim, [Boundary](Spec/J0/Boundary.lean)
for the extraction assumptions and [Expr](Spec/Swirl/Expr.lean) for the
interpreter. The only circuit data in the trusted specification is the
[generated key export](Spec/J0/Generated.lean). The readable row layouts,
message matching rules and inductions are in [Proof/J0](Proof/J0) and
[Proof/Swirl](Proof/Swirl). The [solution](Proof/J0/Solution.lean) assembles
the local results.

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
Use the repository's pinned Rust and Lean toolchains.
To check just this challenge with the shared link checks, run

```sh
python3 fv/verify.py --challenge j0
```

## Standalone end-to-end goal

[`Spec/EndToEnd.lean`](Spec/EndToEnd.lean) defines `VLean.EndToEnd.Soundness`.
For a fixed theorem and its statement dependencies with no joint model, the
goal bounds the probability that a prover wins from the empty accumulator.
It assumes recursive extraction and checks the public values down to the
batch witnesses. Local circuit checks and consumer encodings are parameters.
There is no proof or comparator challenge for this goal.

The game uses VCVio's `OracleComp` and `simulateQ`. Setup, prover and verifier
share a single uniform permutation. A pair counts once, even if queried in
both directions. The prover can also draw private randomness. Only this
standalone specification imports VCVio among the trusted sources. The
[proof-side encoding](Proof/J0/Encoding.lean) relates its digests and roots
to eight little-endian BabyBear limbs and checks the feed-forward convention.
[Game](Proof/J0/Game.lean) specializes the J0 result to any permutation and
any finite set of exposed inputs using the game's types. It characterizes
`Bad` as an exposed zero or a collision on distinct inputs. Instantiating the
game's local checks, relating their calls to the handler's final state, and
bounding the probability of this event remain open. The comparator covers
the standalone J0 result. The full, `--quick` and `--proof-side` modes also
build the two bridges and check their axioms. Their definitions and statements
remain proof-side code for review.
To build the goal alone, run
`lake build Spec.EndToEnd` from `fv/`.

## Trusted and untrusted

`fv/Spec` is trusted: the rules, the admission relation, the translation, the
reserved records and the generated data files. `fv/Proof` is untrusted and
checked by the kernel. The proof derives the headline from three tiered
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
