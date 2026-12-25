# K setup coefficient provenance

Run from the repository root with the locked Rust dependencies in Cargo's cache
and a working systemd user manager.

```sh
python3 fv/check_k_provenance.py
```

The check runs Cargo offline under a 4 GiB memory limit with swap disabled and
two build and Rayon threads. It uses `target/k-provenance` for builds and creates
a disposable source copy there for the audit binary. It regenerates and
byte-compares the existing production K export, which checks the K pre-hash and
Link cache pins, and the existing setup export, which replays the concrete
compression DAG. The audit needs no Lean build.

The 3,016 entries in `CandidateSlots.lean` are AIR node replacements. They refer
to 2,000 signed parameter positions from 125 digest entries. Each distinct
setup DAG result gets eight distinct field tags, with each negative tag
derived by field negation. The only permitted alias pairs are the reserved
and quotient names and addresses of `Quot`, `Quot.mk`, `Quot.lift`, and
`Quot.ind`. Each pair must have the same full digest and the same result
index in the regenerated setup program. Different setup results receive
different tags even when individual concrete limbs agree.

The nested view uses eight of these replacements for the empty axiom set.
AIR 239 compares all eight limbs at each of its three natural and seven
string pin reads. The ten comparisons share the same eight parameter nodes.

The audit binary snapshots an uninstrumented `KernelCircuit::new().keygen`
using the production engine preset. The Python script then redirects the
circuit crate's hash API calls in the disposable copy through the audit facade.
The facade selects each result by source and checks all eight concrete limbs
against the setup export. The binary uses the same constructor, grouping,
padding checks and keygen after instrumentation. For each of three independent
tag assignments, it replaces the specified constant nodes in the native VK and
requires exact equality with the tagged VK for every node, node index, constraint
root, interaction count and message, bus, weight, AIR shape and height limit.
This also checks the final Poseidon2 AIR. The VK pre-hash is checked on the
production export because it commits to the concrete coefficients.

## Reviewed source paths

| Rust source | Coefficient path |
| --- | --- |
| `vlean-circuit/src/air.rs` | `Spec::hash_start` folds an all-constant header with initial state zero. The facade labels the output by the complete padded header before it enters `E::constant`. Headers with row-dependent fields enter the Compress bus. `Spec::compress` uses each left limb in its message and subtracts it from the corresponding output limb. |
| `axiom.rs`, `boundary.rs`, `judgment.rs`, `names.rs` | The empty axiom set, empty export tree, fact interface and anonymous name each come from a fixed header. The fixed `_nested` digest comes from a name extension. The eager reduction name digest in `rule/guard.rs` only selects a reserved address at construction time. |
| `store.rs` | Reserved names and the Nat primitive table use the first limb as an offset in `is_zero`. For the full comparison, all eight name and address limbs become coefficients of the corresponding selector cell through `E::scale`. The builds keep both first-limb distinctness assertions enabled. |
| `rule.rs`, `rule/natural.rs`, `rule/string.rs`, `rule/family.rs`, `rule/guard.rs`, `rule/nested_public/view.rs` | Literal types and constructors, Nat operation and boolean result addresses, string/list/character constants, binder annotations, and the eager reduction guard use the corresponding reserved source. The facade identifies the source by spelling and checks the address produced by the original API. |
| `boundary.rs`, `rule/quotient.rs` | Imports, admissions and reductions use the package's Eq address/type and member name, type, address and info. Quotient admissions also use the member core. The core facade checks which tagged address/interface pair and empty axiom set the call consumed, then derives the concrete core from the native package and identifies its own setup result. |
| `air.rs`, `air/group.rs`, `groups.rs` | Affine offsets and coefficients propagate through addition, subtraction, scaling, and the fold in `E::symbolic`. Grouping substitutes the member-valid selector with one on member rows, merges coefficients and zeros, reuses auxiliary products by a canonical key, drops the checked padding guards and identically zero constant constraints, and emits selector-scoped constraints and interactions. The group padding hash computes witness column values for `check_padding`; its result never becomes an AIR coefficient. |
| Locked `openvm-stark-backend`, `air_builders/symbolic/dag.rs` and `keygen/mod.rs` | Keygen builds the symbolic constraints and interactions, folds constant subexpressions, interns nodes and sorts/deduplicates the constraint roots. The comparison uses the resulting production VK rather than building a separate DAG with different folding rules. |

The source pin covers the circuit and hash crates, the rule schema consumed by
K, and the dependency lock. Refresh it only after inspecting changes to the
coefficient paths. The expected DAG starts from the actual VK, with the original
literal checked before changing each listed node. This follows `Encoding.lean`'s
`readNode` and `readAir`, which check the original literal, put the parameter
at its node index, then resolve later references using that node array. An unrelated use merged into that
node, a coefficient missing from the list, or a fold that changes the VK shape
under tagging causes a mismatch when the tagged rebuild differs.

This is a structural differential audit of the pinned implementation. It
runs field-valued tags through the real lowering, so it checks every consumer
in the resulting DAG, including ones shared by roots and bus messages. It
does not propagate indeterminates through Rust field arithmetic or prove that
every possible assignment takes the same construction branches. Algebraic
coincidences across all three assignments and computations erased identically
by construction are outside the dynamic check. The source inspection covers
the sources and construction paths above. The check relies on the existing
concrete setup export for declaration-to-address correspondence and on
`Setup.lean` to enforce the two first-limb conditions for oracle runs. It
neither proves correctness of the oracle instantiation nor checks any theorem
with Lean's comparator.
