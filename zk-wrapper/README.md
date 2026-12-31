# ZK wrapper for a closed Join

This prototype proves that VLean accepts a Join from `vlean_hash::empty()` to
the supplied output root. The eight canonical BabyBear limbs of that root, in
native order, are the only public inputs. The wrapper does not constrain the tree’s
cardinality. Do any pruning first with VLean's `Rearrange`.

The certificate says nothing on its own about a particular theorem, opening,
axiom policy or number of terms. The root is an ordinary VLean digest. Someone
who can guess a tree can compute its digest and compare it with the public root.

## Try it

Run from this directory. This is a separate Cargo workspace with the repository's
Rust toolchain. Allow several minutes and use a machine with 32 GiB of RAM.
The setup helper needs Python 3.12+ and a normal crates.io Cargo cache.

```sh
cargo build --release --locked
python3 fast-setup.py target/keys
bin=target/release/vlean-zk-wrapper

"$bin" wrap target/keys ../examples/riemann-hypothesis/riemannHypothesis.vclaim target/example.np

root=51d792b50e7ea6965e4851446fc3a3353d0885122e46706f6a58ce9d27f3f020
"$bin" verify target/keys "$root" target/example.np
```

Setup creates a new directory. Reuse it for subsequent proofs. The prover needs
both `wrapper.nps` and `wrapper.pkv`. A verifier needs just `wrapper.pkv`, the
expected output root from the application, and the `.np` certificate. Both
commands print the root on success. Use a fresh output filename for each proof.

The input can be a raw `openvm-stark-v1` Join, or a VLean `.vclaim` or `.vlean`
document. The document reader checks its usual file format and the CLI checks
the header against the proof. Only the raw Join enters the root prover.

**Publish only the certificate and the output root.** Keep the Join, the
intermediate root proof and witness data private. The CLI keeps those
intermediates in memory.

## Rust crates

[vlean-zk-root](root/src/lib.rs) checks the raw Join, proves the root STARK
and verifies it locally. It builds independently of the OpenVM static verifier
and ProveKit. [vlean-zk-wrapper](wrapper/src/lib.rs) consumes the resulting
`RootProof`, records the static verifier and produces the ProveKit certificate.
It also provides the CLI and the certificate verifier.

Call `vlean_zk_wrapper::wrap(keys, join_bytes)` to run both stages at once.
To handle the intermediate proof in your own process, call each crate directly.

```rust
let root = vlean_zk_root::prove(join_bytes)?;
let (output, certificate) = vlean_zk_wrapper::wrap_root(keys, root)?;
assert_eq!(output, expected_output);
vlean_zk_wrapper::verify(keys, expected_output, &certificate)?;
```

The verifier takes an independently supplied `expected_output`. It needs no
access to the private `RootProof`.

## What is checked

1. [The root STARK](root/src/lib.rs) verifies a single recursive Join using
   OpenVM's one-child recursive verifier and root parameters. The prover
   first checks the native Join and applies one unary `Replace(&[])` identity
   step, or two for a first-layer Join. This preserves both roots and puts
   all inputs in the same flag-2, depth-2 profile. The circuit checks that
   profile independently. Its one-row AIR receives all 66 metadata values,
   the empty initial root, the eight output limbs, the verifier pre-hash and
   the cached commitment of child AIR 3. The four key pairs come from local
   key generation checked against VLean's embedded keys.
2. [The static verifier](wrapper/src/circuit.rs) runs OpenVM's Halo2 constraints on
   the root STARK. The root changes the hash and transcript configuration
   and fixes all trace heights so a single static circuit can handle different
   Join shapes. The first stock AIR follows the one-row AIR at index 1. Its
   eight public values are constrained to the local commitment to the Join
   constraint DAG. Only the canonical transcript cells of AIR 0 become public.
3. [The exporter](wrapper/src/export.rs) uses the full recording builder. It merges
   copy classes, substitutes constants, emits each enabled `a + b*c = d`
   gate as ACIR and lowers the 22-bit range table to range checks. It binds
   each public position to a distinct ACIR input. ProveKit 1.2.1 compiles
   that program to R1CS with its lookup challenges and opening masks. Halo2
   supplies constraints and assignments only. There is no KZG proof or SRS.
4. Setup uses the bundled public example to record the fixed circuit. The
   prover checks the same ACIR digest for every Join. The wrapper checks
   SHA-256 pins on the complete serialized keys before decoding them.
   Verification requires exact equality with the expected eight public
   inputs and a valid ProveKit proof. The prover verifies its own serialized
   certificate before returning it.

## Setup cost and limitations

The circuit has 10,295,001 constraints and 12,345,190 witnesses. On a
16-vCPU Linux machine, the public example produced a 989,508-byte certificate.
The reusable scheme and verification key were about 149 MB and 99 MB.
The first accelerated setup took 138 seconds after building, with a peak
resident size of 13.4 GiB. Wrapping and checking the example took 156 seconds
with a peak of 12.1 GiB while another build was running. These are individual
runs on this machine.

The stock `vlean-zk-wrapper setup NEW_DIR` uses ProveKit's pairwise duplicate
scan on a LogUp sum with millions of terms. [fast-setup.py](fast-setup.py)
checks the crate archive against the lock file and builds a temporary copy
with the same duplicate predicate implemented by a hash set for long rows.
It keeps canonicalization and constraint generation unchanged and uses a
separate build directory. The regular prover and verifier use stock crates.
Setup checks both generated files against the same pins. A change to the
circuit, compiler or serialization requires reviewing and reproducing these
pins.

A fresh accelerated setup after the split reproduced the pinned ACIR digest
and both original key files byte for byte. The rebuilt CLI verified the
earlier example certificate using the regenerated verification key.

The fixed heights were calibrated on the example. An input that cannot be
padded to this shape fails. Coverage of the largest allowed Join shapes has
not been established. This is an experimental wrapper without an independent
audit or formal equivalence proof. The privacy claim relies on ProveKit's
zero-knowledge protocol and its implementation. It does not cover local
timing, memory or file access.

## Tests

Run these commands from `zk-wrapper/`. The repository's top-level Cargo
workspace and CI test jobs do not include these crates.

```sh
cargo test --release --locked -p vlean-zk-root
cargo test --release --locked --workspace
cargo test --release --locked -p vlean-zk-wrapper -- --ignored
```

The first command tests just the root crate. The ordinary suite includes a
valid Join with a nonempty initial root, a comparison of the root AIR's received
messages with a native Join on each bus, exporter checks and a small randomized
ProveKit round trip.

The last command requires setup in `target/keys`. Run it after setup finishes
to avoid overlapping their memory peaks. It exercises `wrap` on the original
example and the two-stage API on a tree pruned to one leaf. It also checks
rejection of a wrong root, changes to each public limb, truncation and proof
corruption.
