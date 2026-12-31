# ZK wrapper for a closed Join

This prototype proves that VLean accepts a Join from `vlean_hash::empty()` to
the supplied output root. The eight canonical BabyBear limbs of that root, in
native order, are the only public inputs. The wrapper does not constrain the tree’s
cardinality. Use `vlean prune` first to choose the leaves to keep.

The certificate says nothing on its own about a particular theorem, opening,
axiom policy or number of terms. The root is an ordinary VLean digest. Someone
who can guess a tree can compute its digest and compare it with the public root.

## Use the VLean CLI

Run from the repository root on a machine with 32 GiB of RAM.
Allow several minutes each for one-time setup and for wrapping a proof.

```sh
cargo build --release --locked -p vlean-cli --features zk
export PATH="$PWD/target/release:$PATH"
vlean zk setup
vlean wrap examples/riemann-hypothesis/riemannHypothesis.vclaim -o example.vzk

root=51d792b50e7ea6965e4851446fc3a3353d0885122e46706f6a58ce9d27f3f020
vlean zk verify example.vzk --root "$root"
```

Setup requires a new directory and defaults to
`$XDG_CACHE_HOME/vlean/zk/<circuit-id>`, falling back
to `~/.cache/vlean/zk/<circuit-id>`. To choose a different directory, run
`vlean zk setup --keys DIR` and pass `--keys DIR` to `wrap` and
`zk verify` or `comparator --zk`. The prover needs both `wrapper.nps` and `wrapper.pkv`. A verifier
only needs `wrapper.pkv`. The circuit ID is the pinned verification key digest.

### Select declarations before wrapping

The following example uses the small test export. Proving and pruning require
Linux systemd memory scopes. The ordinary CLI includes `prune` without the `zk` feature.

```sh
vlean prove tests/lean/PhaseA.ndjson --work-dir prove.work --rows 4096 -o all.vlean
vlean prune all.vlean useAxiom idProof --dry-run --json
vlean prune all.vlean useAxiom idProof -o pair.vlean
vlean wrap pair.vlean -o pair.vzk

root=5d36affe5d98387e5a44191d370aaa036b6bc06c10d017ab36d2813637a8450c
vlean zk verify pair.vzk --root "$root"
```

Pruning uses Join's `Rearrange` to build a balanced tree in selector order.
Repeating a selector repeats that leaf. Select by display name, `address=H`
or `core=H`. Ambiguous matches across distinct leaf commitments fail.
Supply `--base FILE` for referenced publications and `--work-dir DIR` to change
the default `OUTPUT.work`. A dry run reports the planned root under `output.root`
and reads the layout without checking its proof. Names are display metadata.
For a verifier, derive the expected root from trusted commitments and ordering.

Pruning preserves the initial root. Aggregate any necessary bases first so the
Join starts at the empty root. `vlean open` preserves the full output root.
By default, wrapping a claim omits its openings and certifies the same root as
wrapping the original publication.

Use a new certificate filename for each proof. The main CLI writes a `.vzk`
file containing the eight-byte header `VLEANZK\x01` and an uncompressed
Postcard `NoirProof`. It limits certificates to 4 MiB and checks canonical
encoding. All four commands accept `--json`. A successful verification reports
`result` and `after`. The verifier requires `--root` even with JSON output.

### Verify selected theorems with the comparator

Use `vlean open` to select public openings, then replace the Join with a
certificate. The example opens both leaves of the pruned tree. The supplied
configuration requests only `useAxiom`. The comparator also checks the opening
and axiom policy for `idProof` because the claim includes it.

```sh
(umask 077 && vlean open pair.vlean useAxiom idProof -o private.vclaim)
vlean wrap --with-openings private.vclaim -o solution.zk.vclaim
vlean comparator --zk --claim solution.zk.vclaim \
  --config tests/lean/PhaseA.comparator.json \
  --challenge-from-export tests/lean/PhaseA.ndjson
```

**Share only `solution.zk.vclaim` for this workflow.** It contains the usual
claim header, axiom sets and openings. The final proof record uses codec
`vlean-zk-v1` and contains the complete base64-encoded VZK certificate. The
input `private.vclaim` contains the original Join. Choose openings carefully.
Every opening in that file becomes public, including its position in the file,
declaration preimages, axiom digests, path directions and sibling hashes.
Someone can compare a sibling hash with a guessed lemma or a known subtree.
To avoid publishing hashes of unselected declarations, prune to exactly the
theorems you wish to disclose and open all of them before wrapping.

The wrapped claim reader and writer limit files to 64 MiB, each JSON line to
8 MiB, the binary certificate to 4 MiB and the number of openings to 65,536.
Before proving, the writer reserves space within the 64 MiB limit for the
largest base64-encoded certificate and its JSON framing. The total axiom count
across openings is limited to 1,048,576, counting each use of a shared set.
The native claim format is unchanged.

The verifier supplies a trusted challenge. Omit `--challenge-from-export` to
build the configured challenge module locally with Lake. The comparator
requires an empty initial root and checks the certificate against the same
output root reconstructed by every opening. It matches each requested
theorem's address and information digest and applies the axiom allowlist to
all openings. These checks are outside the circuit. The comparator accepts
only native Join claims by default and only wrapped claims with `--zk`.
Neither mode accepts a bare root certificate.

### Sharing a root certificate online

**Publish only the `.vzk` file and the expected output root.** The file contains
the eight public root limbs and two byte strings from ProveKit, the transcript
and verification hints. Its format has no field for the original Join, the
intermediate root proof, the witness map, declaration names, paths or axiom
lists. The wrapper keeps the intermediate proof and witness in memory.

The transcript and hints are public. Their privacy relies on the masking in
[ProveKit's native Spartan and WHIR proof](https://world.org/blog/engineering/provekit-privacy-for-the-real-world).
VLean uses the Rust prover and verifier directly. The [v1.2.0 release](https://github.com/worldfnd/provekit/releases/tag/v1.2.0)
switched to ZO0K and disabled Groth16 export.

According to the [WHIR documentation](https://github.com/worldfnd/whir/blob/c6512dc0643973f8baa87e6509ef9d74013e4343/README.md#background),
`Mode::ZeroKnowledge` hides the witness beyond the claimed evaluations.
ProveKit v1.2.1 [selects that mode](https://github.com/worldfnd/provekit/blob/v1.2.1/provekit/r1cs-compiler/src/whir_r1cs.rs#L89-L99)
and [masks the evaluations themselves](https://github.com/worldfnd/provekit/blob/v1.2.1/provekit/r1cs-compiler/src/noir_to_r1cs.rs#L291-L321).
During setup and before proving, VLean checks the random witness columns
and six corresponding R1CS rows. These checks do not prove zero knowledge.

[Least Authority's May 2026 audit](https://leastauthority.com/wp-content/uploads/2026/08/Least-Authority-Tools-for-Humanity-ZK-Prover-Updated-Final-Audit-Report.pdf#page=3)
covered earlier revisions of ProveKit and WHIR. It predates the switch to
ZO0K and does not cover this wrapper.

Fresh proofs of the same tree still have the same public root. Anyone with a
candidate tree can compare roots. Choose a neutral filename if the selection
is private. Keep the input documents and logs private as well. Applications
embedding the libraries should avoid forwarding dependency debug traces, which
can include intermediate values.

## Standalone example

Run from `zk-wrapper/` to use the separate Cargo workspace and the original
ProveKit `.np` format. This format is separate from the main CLI's `.vzk`.
Standalone verification requires the exact Zstandard encoding emitted by the
pinned ProveKit build, with a 4 MiB file limit.

```sh
cargo build --release --locked
bin=target/release/vlean-zk-wrapper
"$bin" setup target/keys

"$bin" wrap target/keys ../examples/riemann-hypothesis/riemannHypothesis.vclaim target/example.np

root=51d792b50e7ea6965e4851446fc3a3353d0885122e46706f6a58ce9d27f3f020
"$bin" verify target/keys "$root" target/example.np
```

The input can be a raw `openvm-stark-v1` Join, or a VLean `.vclaim` or `.vlean`
document. The document reader checks its usual file format and the CLI checks
the header against the proof. Only the raw Join enters the root prover.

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
One-time setup took 162 seconds and peaked at 13.5 GiB while other builds
were running. Both files matched the previous keys byte for byte. The
reusable scheme and verification key were about 149 MB and 99 MB.
Wrapping and checking the example took 156 seconds
with a peak of 12.1 GiB while another build was running. These are individual
runs on this machine.

Both workspaces use the stable [ProveKit v1.2.1 release](https://github.com/worldfnd/provekit/releases/tag/v1.2.1)
with [one change to `provekit-common`](https://github.com/gio54321/provekit/commit/f0bc0fdd21aa4e5aad60c5b9931622c019a44cbf).
During setup, one LogUp sum has 2,301,272 distinct witness indices. Checking
all pairs would take about 2.65 trillion comparisons. The fork uses a hash
set to detect duplicates in rows longer than 64 terms and preserves term order.
The prover, verifier and R1CS compiler crates come from crates.io.

Setup checks both generated files against the same pins. A change to the
circuit, compiler or serialization requires reviewing and reproducing these
pins.

The fixed heights were calibrated on the example. An input that cannot be
padded to this shape fails. Coverage of the largest allowed Join shapes has
not been established. This is an experimental wrapper without an independent
audit or formal equivalence proof. The privacy claim relies on ProveKit's
zero-knowledge protocol and its implementation. It does not cover local
timing, memory or file access.

## Tests

Run these commands from `zk-wrapper/`. CI runs the wrapper library tests and
the main CLI's lightweight tests. It also records the real static verifier,
checks the ACIR digest and eight public root limbs, and requires the exporter
to reject a changed DAG commitment. Setup, proving and verification check the
embedded Join keys against the digest used when generating the wrapper.

When running CI manually, enable `regenerate_zk_keys` to check both serialized
keys against their pins and wrap the example. The job checks acceptance of the
expected root and rejection of the empty root.

```sh
cargo test --release --locked -p vlean-zk-root
cargo test --release --locked --workspace
cargo test --release --locked -p vlean-zk-wrapper -- --ignored --test-threads=1
```

The first command tests just the root crate. The ordinary suite includes a
valid Join with a nonempty initial root, a comparison of the root AIR's received
messages with a native Join on each bus, exporter checks and a small randomized
ProveKit round trip.

The last command requires setup in `target/keys`. Run it after setup finishes
to avoid overlapping their memory peaks. It checks mask placement in the real
scheme, exercises `wrap` on the original
example and the two-stage API on a tree pruned to one leaf. It also checks
rejection of a wrong root, changes to each public limb, truncation and proof
corruption.

From the repository root, exercise the CLI with keys in `zk-wrapper/target/keys`.
The full test wraps a first-layer Join, then prunes to two leaves, opens one,
wraps the claim and verifies the two-leaf root with only the cached verification key.
It compares native and wrapped verdicts and checks rejection of mismatched
certificates, missing theorems and disallowed axioms in extra openings.

```sh
cargo test --release --locked -p vlean-cli --features zk --test zk --test rearrange
cargo test --release --locked -p vlean-cli --features zk --test zk -- --ignored
```
