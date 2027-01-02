# VLean

VLean (Verifiable Lean) produces a short cryptographic proof that a collection of Lean 4 terms is well-typed in the reference type theory. A verifier can check that proofs exist for a given set of theorems without running the Lean kernel or re-checking the libraries they depend on.

> **Disclaimer**: this is research code at an early stage, mostly written by agents under close human supervision. Expect bugs and breaking changes!

## Goals

Downloading millions of lines of Lean, building them and replaying the kernel just to check a handful of theorems is annoying and inefficient. We'd like to produce a succinct proof for a whole library once, publish it and let everyone else build on top of it.

- **Succinctness.** The proof is reasonably small and fast to verify, whatever the size of the library behind it. We mean succinct relative to the original Lean files and term exports, even though hash-based proofs are technically not succinct. In practice, our hash-based proofs are a few hundred kilobytes and take milliseconds to verify.
- **Incrementality.** We use recursion to compress an arbitrarily large set of checked terms into a single proof. To extend a library, we only have to prove the new declarations. We can also combine proofs of independently developed libraries and deduplicate their shared dependencies.
- **Explicit terms.** Each declaration commits to the definitions it depends on, all the way down. Two definitions with the same name but different bodies get distinct keys in the accumulator. We also keep track of the axioms each declaration relies on.
- **Practicality.** The prover runs in a reasonable amount of time. On one RTX PRO 6000, [recording and proving Mathlib](docs/gpu-proving.md#published-examples) took 42 min 09 s. Extending it with the [compact Riemann hypothesis formalization](examples/riemann-hypothesis/) took another 24 min 52 s.

## Architecture

The kernel is written as a Plonky3 circuit, based on the [SWIRL](https://openvm.dev/swirl.pdf) proof system by OpenVM. SWIRL is a nice target for two reasons.

1. Its bus-centric architecture suits rule checking well.
2. It provides a reasonably efficient recursion circuit, which we use to continuously aggregate and update proofs.

The **Kernel** circuit checks a batch of declarations assuming its imports are valid. The **Link** circuit checks that the imports are already in a Merkle tree of checked declarations and adds the new declarations as leaves. The **Join** circuit recursively combines these proofs and lets us rearrange or prune the tree.

A declaration’s address hashes its name and type, and for definitions, its body. References to other declarations use their addresses. For theorems we leave out the proof term, so two proofs of the same statement give us the same address.

To check a theorem from a VLean proof, a user computes its address from the Lean export, checks its axiom list and verifies a Merkle path to the proven root. See the [blog post](https://blog.zksecurity.xyz/posts/vlean/) for a walkthrough.

## Getting started

### Build the CLI

Build the CPU verifier from the repository root.

```sh
cargo build --release --locked --bin vlean
export PATH="$PWD/target/release:$PATH"
```

### Verify the Riemann hypothesis proof

With Elan on your path, run this in [`examples/riemann-hypothesis`](examples/riemann-hypothesis/).

```sh
vlean comparator --config comparator.json --claim riemannHypothesis.vclaim
```

Lake builds the [Lean statement](examples/riemann-hypothesis/Challenge.lean) on the first run. VLean checks the proof against that statement and the [allowed axioms](examples/riemann-hypothesis/comparator.json). You should see `Result: accepted`.

### Verify a theorem from Mathlib

[Unpack the Mathlib publication and open a claim](examples/mathlib/README.md).
The example checks the theorem’s address and allows only
`propext`, `Quot.sound` and `Classical.choice`.

## Security

We target **100 bits of security** using SWIRL’s production settings.

We’ve also [formalized end-to-end soundness in Lean](fv/README.md#adaptive-end-to-end-soundness) for the circuit implementation. We assume ideal recursive knowledge extraction for SWIRL and binding of the verification keys, and model Poseidon2 as an ideal random permutation.

> **Main theorem** ([`VLean.EndToEnd.production_sound`](fv/Proof/EndToEnd/Static/Validated.lean#L69)). Fix a set-theoretic universe $V$ and a budget of $q$ distinct permutation input-output pairs. Starting from the empty root, the probability that an adaptive prover gets the verifier to accept a theorem whose statement and dependencies have no joint model in $V$ is at most $q / 2^{124}$.

This bound covers the exported circuits and the Lean model of claim encoding. It does not account for concrete SWIRL protocol errors, wire parsing and the correspondence between the Rust and Lean encoders.

## License

VLean is licensed under the [Apache License 2.0](LICENSE); see [NOTICE](NOTICE).
