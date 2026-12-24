# Production kernel key export

From the repository root, regenerate into an empty directory under the same
resource limits as the other verification builds.

```sh
systemd-run --user --scope --quiet -p MemoryMax=5G -p MemorySwapMax=0 -- \
  env LEAN_NUM_THREADS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 \
  cargo run --locked --release --quiet -p vlean-join --example export_j0_vk \
  -- --kernel OUTPUT_DIRECTORY
```

Compare the generated files byte for byte with `Proof/K/Generated.lean`,
`Proof/K/Data0.lean` through `Proof/K/Data15.lean`, `Proof/K/CandidateSlots.lean`,
and `Proof/K/LiteralInventory.md`. The output directory should start empty so a
removed file is detected. From `fv`, build and run the differential check under
the same limits.

```sh
lake build Proof.K.Check
lake env lean --run Proof/K/Check.lean
```

The exporter constructs `KernelCircuit::new()` with the production
`app_params_with_100_bits_security(24)` preset. It checks K's pre-hash and the
commitment of the child DAG that the production Link key consumes against the
existing K pins. All 256 VK shapes, their required flags, and every surviving
height inequality are included. The 255 modeled AIRs retain every symbolic
node, constraint root and interaction in VK order. The final Poseidon2 AIR
contributes its shape and is represented at the cut by the frozen oracle
provider. The exporter checks both final registers and their column layouts,
rejects Permute outside the final AIR, and matches all 505 compression
requests against the production compression columns, including feed-forward
subtraction, and checks their boolean multiplicity constraints. The stock bound is one compression provider event per row of the
final AIR, whose height is bounded by the maximum log height 24.

`VLean.K.Generated.concreteCircuit` decodes to an
`Option VLean.Swirl.OracleCircuit` with the concrete production literals. The
decoder rejects malformed streams and keeps the provider shape in VK order.
The differential check evaluates every constraint root and each signed
interaction on first, interior and last frames, using Rust's production DAG
evaluation and Lean's frozen row evaluator.

## Oracle setup work

`LiteralInventory.md` records each constant node and its matches to known
concrete hash results. The matches include static headers folded by
`Spec::hash_start`, negative limbs from feed-forward subtraction and affine
offsets, reserved names and declaration addresses, the forbidden `_nested`
name, and the fixed quotient type, address, interface and core digests. The
candidate slots use the first match for concrete round-trip testing. The
report retains aliases, including the reserved and quotient sources for the
same quotient addresses and names.

`decodeCircuit` accepts per-AIR replacements in DAG node order. Each
replacement verifies its node index and expected concrete literal before
using a parameter reference for all of that node's consumers. The
differential check verifies each candidate parameter against the original
literal, checks structural equality of every constraint and interaction after
substitution, and evaluates the resulting circuit using `concreteParams`.

[Setup](Setup.md) replays the headers, reserved names, declaration and
interface digests and quotient package against the same oracle as the game.
It checks first-limb collisions separately in both selector tables.
[SetupLogged](SetupLogged.lean) connects a successful run to the final log.

The [source audit](Provenance.md) tests every replacement against three
tagged key generations. `verify.py` checks the audited input pins, root
aliases and signed slots. The full tagged comparison runs separately.
It cannot prove correspondence for arbitrary field assignments or recover
an expression erased identically during all key generations.

[Load](Load.lean) reduces successful decoding to the individual AIRs and
checks the full decodes of AIRs 0 and 3 and the header of AIR 244. The
remaining decodes and the full inventory checks are executable fixtures.
The [theorem-row bound](../EndToEnd/TheoremRow.lean) explicitly requires
the key checks.

## From checked rows to admission

[Batch](Judgment/Batch.lean) derives local readers for the expression,
level, array and literal stores. A shared log supplies the corresponding
digest readers. The batch still takes a map from declaration addresses
to semantic slots. [Readback](../EndToEnd/Readback.lean) uses that map to
translate the opened type back to the consumer's syntax, including its
universe parameter names, projections and packed literals.

[Induction](Judgment/Induction.lean) follows the ranks on buses 18–21.
The `Remaining` fields list which rows still need a proof by excluding
the rows already handled in each branch. The induction uses the existing
rules for typing, reduction and conversion. For example, the lambda and
Pi comparisons use [substitution](Instantiation.lean) on both bodies
with the same fresh free variable. Lambda comparison also checks the
opened bodies whenever their identifiers differ.

The [routing inventory](JudgmentRouting/Inventory.lean) has 102 provider
registers across these four buses. This is a count of registers. A rule
can have several registers, and many rules use other buses. The schema
has 337 [main rules](../../../docs/rule-fields.json) and 865
[nested public certificate rules](../../../docs/nested-public/).
For example, the [nested level](Nested/Levels.lean) and
[replacement and erasure](Nested/Apps.lean) proofs contribute to the
certificate interpretation outside the four judgment buses.

[Declaration types](Slot/Type.lean) can become available before a whole
family has been admitted. [Admission intervals](Spans.lean) separate
different declarations, and [availability](Slot/Availability.lean) shows
that a rank-zero type lookup always has an imported slot. The slot source
authenticates its CORE. Interpreting the type also requires the expression
hash lookup on the particular row that provided the type.

[Schedule](Schedule.lean) gives each distinct imported core one producer
before its first use. Multiple cores can come from the same batch. The
import rows retain all occurrences, including repeats. This order covers
the dependencies between batches. Within each batch, the rank induction
still has to justify every premise used to admit a declaration.

[BatchAdmission](../EndToEnd/BatchAdmission.lean) states exactly what is
still needed to add the theorem to a history. This includes the remaining
rules and their auxiliary operations, previous imports interpreted in a
common context, freshness and address-to-name agreement. The proof of
the earlier history and its correspondence to all context declarations
remains open.
