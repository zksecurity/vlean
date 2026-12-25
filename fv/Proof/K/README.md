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
[static loader](../EndToEnd/Static.lean) decodes the production export and
checks the full inventory by execution. Each successful result carries the
proofs used by [end-to-end soundness](../EndToEnd/Solution.lean). Success
on the concrete data is tested separately by `fv/verify.py`.

## From checked rows to admission

[Batch](Judgment/Batch.lean) derives local readers for the expression,
level, array and literal stores. A shared log supplies the corresponding
digest readers. The batch still takes a map from declaration addresses
to semantic slots. [Readback](../EndToEnd/Readback.lean) uses that map to
translate the opened type back to the consumer's syntax, including its
universe parameter names, projections and packed literals.

[Induction](Judgment/Induction.lean) follows the ranks on buses 18–21.
The proof checks that the case split exhausts all 12 Check, 12 Infer,
44 Red and 34 DefEq providers, including the imported judgments.
The induction uses the existing rules for typing, reduction and conversion. For example, the lambda and
Pi comparisons use [substitution](Instantiation.lean) on both bodies
with the same fresh free variable. Lambda comparison also checks the
opened bodies whenever their identifiers differ.

This dispatch still uses the [declaration observations](History/Judgments.lean)
at the chosen admission cutoff. A slot row can belong to a declaration
that is still pending. [Published kinds](History/PublishedKinds.lean)
therefore derives the semantic kind and eliminator flag only when the
slot already has a type in that context. The same issue arises for
nonzero primitive classes in [AIR 234](Judgment/Grouped/Primitive.lean).

The [routing inventory](JudgmentRouting/Inventory.lean) has 102 provider
registers across these four buses. This is a count of registers. A rule
can have several registers, and many rules use other buses. The schema
has 337 [main rules](../../../docs/rule-fields.json) and 865
[nested public certificate rules](../../../docs/nested-public/).
The [certificate proof](Nested/Formation/Certificate.lean) combines the
nested rule proofs. It starts at a single `NpCertified` request, recovers
the ordered tables and checks the ten groups of premises at one header.
It yields the existing `RelaxedCertificate` under the key checks, earlier
declaration observations, and freshness and naming conditions.
The [source view](History/Window.lean) includes the entries available at
the start of the block and the constructors of each included former.

[Declaration types](Slot/Type.lean) can become available before a whole
family has been admitted. [Admission intervals](Spans.lean) separate
different declarations, and [availability](Slot/Availability.lean) shows
that a rank-zero type lookup always has an imported slot. The slot source
authenticates its CORE. Interpreting the type also requires the expression
hash lookup on the particular row that provided the type.

[Schedule](Schedule.lean) gives each distinct imported core one producer
before its first use. Multiple cores can come from the same batch. The
import rows retain all occurrences, including repeats. Within a batch
[the history induction](History/Prefix.lean) uses ordinary declaration ranks
as cutoffs. The [span proof](History/Completed.lean) shows that a family
type available before a cutoff comes from an already completed family.
[Member publication](History/Members.lean) and [package exports](History/Packages.lean)
use the same admitted declarations for local lookups and later imports.

[Package installation](History/Installation.lean) handles quotient
declarations on AIR 211, staged families on AIR 212, empty and direct
families on AIRs 213 and 214, and nested blocks on AIR 242.
The [interface proof](Slot/FamilyIds.lean) shows that two grouped slots
with the same address have the same identifier within a batch. It covers
imports and local declarations, even when nobody reads the export.
The [package policy](../EndToEnd/Readback/Reserved/Packages.lean) derives
the staged judgments and matches the table records used at installation.
For nested blocks, bus 249 uses the tag-58 digest of the structure and
interface roots. [Source groups](History/Groups.lean) therefore agree on
both roots throughout the member lookups.

The [reserved names](../EndToEnd/Readback/Pins.lean) are recovered from
the logged setup, including member indices inside a family. A single
[assignment](../EndToEnd/Readback/Assignment.lean) gives distinct slots to
distinct addresses across batches and reserves those names for the pins.
The [catalog](../EndToEnd/Readback/Reserved/Catalog/Policy.lean) connects
the setup records with the declaration checks for those reserved roles.

The [AXSET proof](AxiomSets/Points.lean) follows the type and proof fields
of the selected theorem provider. Two proofs of the same theorem can have
different dependencies. The [expression proof](AxiomSets/Expression.lean)
tracks constant reads through these fields. A projection inherits the
target's set, and the [support proof](AxiomSets/Support.lean) recovers its
owner from the typing derivation in a closed set of declarations.
The [selected history](../EndToEnd/Selection/Schedule.lean) replays the
needed declarations for the actual opening. The [nested literal proof](../EndToEnd/Selection/Nested/Funding.lean)
uses the empty-set reads and strict type ranks of AIR 239 to keep the
literal support available in that history.
