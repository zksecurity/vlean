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

An ideal K adapter still needs audited provenance for those replacements,
including checking merged constant uses and folds that may have simplified
away during AIR construction or keygen. It needs one shared-oracle setup
program for the headers and name digests, the canonical declaration and
interface inputs for the reserved address cone (including `autoParam`'s
nested `Lean.Syntax` dependency), and the quotient package and cores derived
from the oracle's `Eq` address. Setup must also handle first-limb collisions in
the reserved-name and Nat-primitive selectors. The candidate circuit and its
concrete setup are a round-trip fixture for the production DAG.
