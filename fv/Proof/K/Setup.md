# K setup replay

`VLean.K.setupParams` computes all digests in `CandidateSlots.lean` through
`EndToEnd.compress`, then emits each limb followed by its field negation. The
reserved-name and Nat-primitive selectors each require distinct first limbs
within their own table, as in `crates/vlean-circuit/src/store.rs`.

The feature-gated exporter runs the consumer's `DeclarationIndex` against
`LiteralAdmission`, `NatArithmetic`, `VectorAttach`, and `KernelNames`. It
checks every reserved address against its pin. This follows the full address
dependencies, including the nested `Lean.Syntax` block in `autoParam`'s type.
The quotient template's Eq pin becomes an edge to the address computed from
the canonical Eq declaration. The exporter also checks the template's Eq
type against the declaration interface.

The exporter merges identical compression calls by full result digest and
rejects inconsistent inputs or aliases with literals. It traverses the
candidate roots and orders their dependencies before emitting
`SetupData.lean`. The literal array contains the zero initial state,
validated headers, and packed payload words. Results in the generated
program are represented by indices into earlier oracle outputs after
feed-forward addition.

## Regenerate and check

Run from the repository root. The optional second output of the exporter
contains the production permutation's full input and output for every replay
query. This transcript is temporary.

```sh
set -eu
setup_tmp="$(mktemp -d)"
trap 'rm -rf "$setup_tmp"' EXIT
k_setup_scope() {
  systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0 -- \
    env LEAN_NUM_THREADS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 "$@"
}
k_setup_scope cargo run --locked --release --quiet -p vlean-verify \
  --features setup-trace --example export_k_setup -- \
  "$setup_tmp/SetupData.lean" "$setup_tmp/oracle-rows"
diff -u fv/Proof/K/SetupData.lean "$setup_tmp/SetupData.lean"
(
  cd fv
  k_setup_scope lake build Proof.K.Setup
  k_setup_scope lake env lean --run CheckKSetup.lean "$setup_tmp/oracle-rows"
)
```

The Rust check replays every compression with the concrete permutation and
compares all signed parameters with the committed candidate digests. The Lean
check compares each forward query with the Rust transcript, all signed
parameters with `Generated.concreteParams`, and exercises collision
rejection. The [source audit](Provenance.md) checks slot provenance by
rebuilding the key under three tagged assignments. Its last section
records the limits of these comparisons.
