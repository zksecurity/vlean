# VLean

VLean (Verifiable Lean) produces a succinct cryptographic proof attesting that a set of Lean 4 terms are well-typed in the reference type theory. A verifier can check that a proof exists for a given set of theorems without running the kernel or re-checking its libraries.

> **Disclaimer**: this is research code at an early stage, mostly written by agents under close human supervision. It is not recommended for production use.

## Goal

Downloading millions of Lean lines, building them and replaying the kernel is annoying and inefficient. The Lean infrastructure of the future needs succinct proofs of huge collections of theorems. VLean aims to replace the need to run the Lean kernel on every declaration with succinct proofs of common theorems.

The main features and ideas of VLean proofs are:

- **Succinctness.** The proof is reasonably small and fast to verify, whatever the size of the library behind it. Here we just mean reasonable succinctness w.r.t. the original Lean files and term exports, even though we use hash-based proofs which are technically not succinct.
- **Incrementality.** We exploit recursion to compress an arbitrarily large set of checked terms into a single proof. This means that we can produce very large sets of declarations, insert them into a cryptographic accumulator, and combine them with new term checking to produce new proofs efficiently. This allows us to create succinct infrastructure for Lean libraries.
- **Explicit terms.** Every term and declaration binds the whole set of terms it depends on, and it also binds over the axioms it relies on. This ensures that the verifier cannot be tricked by redefinition. Two terms with the same name, but different definitions either in the dependencies or in the term itself are treated as distinct keys in the accumulator.
- **Practicality.** The prover should run in a reasonable amount of time. For example, proving all of Mathlib or a large proof like RH should be feasible with moderate hardware requirements. On one RTX PRO 6000, [recording and proving Mathlib](docs/gpu-proving.md#published-examples) took 42 min 26 s. Extending it with the original compact RH formalization took another 25 min 07 s. The verifier should run in a negligible amount of time, and the runtime does depend logarithmically on the number of terms proven in the accumulator, due to the Merkle proof. This can be avoided, though, by pruning the tree, leaving only the relevant theorem, at the cost of additional logarithmic recursion steps by the prover.

## Architecture

The kernel is written as a Plonky3 circuit, based on the [SWIRL](https://openvm.dev/swirl.pdf) proof system by OpenVM. SWIRL is a nice target because:

1. We want to build a bus-centric architecture, which suits rule checking well.
2. It provides a nice and reasonably efficient recursion circuit, which we can leverage to continuously aggregate proofs.

A declaration is identified by an address: a hash of its name and its value, binding also the addresses of everything it mentions. Checked declarations are inserted as leaves of a Merkle tree. To check a theorem from a VLean proof, a user computes its address from the Lean export, looks at its axiom list, and verifies a Merkle path to the proven root.

## Recording derivations

[Record a library](crates/vlean-record/README.md) once to produce a [derivation graph](crates/vlean-dag/README.md) shared across declarations. The graph contains no proof boundaries or row budgets. Give `vlean plan` and `vlean prove` the original export and `--registry library.vreg` to group declarations, assemble certificates from saved steps and replay them. Regenerate earlier `VLEANRG1` files from the original export to include premise edges.

## GPU proving

The [GPU pipeline](crates/vlean-cuda-worker/README.md) plans batches from the shared DAG registry and proves K, Link and Join on CUDA. It uses its own witness generator and publisher. Verify the resulting publication with the ordinary CPU CLI. See [measurements and remaining host work](docs/gpu-proving.md).
