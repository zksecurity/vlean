# VLean

VLean (Verifiable Lean) produces a cryptographic proof that a set of Lean 4 declarations is accepted by the Lean kernel. Someone who holds the proof can be convinced that a theorem was type-checked without running the kernel, and without re-checking the libraries the theorem depends on.

Disclaimer: this is research code at an early stage, mostly written my agents under human supervision.

## Goal

Downloading millions of Lean lines, building them and replaying the kernel is annoying and inefficient. The Lean infrastructure of the future needs succinct proofs of huge collections of theorems. VLean aims to replace the need to run the Lean kernel on every declaration with succinct proofs of common theorems.

The main features and ideas of VLean proofs are:

- **Succinctness.** The proof is reasonably small and fast to verify, whatever the size of the library behind it. Here we just mean reasonable succinctness w.r.t. the original Lean files and term exports, even though we use hash-based proofs which are not technically succinct.
- **Incrementality.** We exploit recursion to compress an arbitrarily large set of checked terms into a single proof. This means that we can produce very large sets of declarations, inserting them into a cryptographic accumulator, and combine them with new term checking to produce new proofs efficiently. This allows to create succinct infrastructure for Lean libraries.
- **Explicit terms.** Every term and declaration binds the whole set of terms it depends on, and it also binds over the axioms it relies on. This ensures that the verifier cannot be tricked by redefinition. Two terms with the same name, but different definitions either in the dependencies or in the term itself are treated as distinct keys in the accumulator.

## Architecture

The planner and proving pipeline produce a four-batch proof from the checked-in PhaseA export. The native verifier authenticates the proof and both public roots under locally generated circuit keys, then checks the theorem against the consumer’s export and axiom policy. Build, prove, resume and verify commands are in [DESIGN.md section 10.10](DESIGN.md#1010-planner-pipeline-and-verifier).

The planner records singletons, cuts oversized units and packs export-order chunks in worker processes. Workers and ordinary coordinator selection use one Rayon thread each. The coordinator gives a cut running alone the serial Rayon width. Faults on cuts and packing chunks are retried in the coordinator. A required singleton fault restarts planning serially and reloads the export. Only `plan` reads `VLEAN_PLAN_WORKERS`. Set it to 1 to run serially or use a higher value to cap the pool. Memory headroom limits worker admission in both cases. The worker count and host leave plan bytes unchanged. `--chunk-rows` controls packing boundaries and can change the root. It defaults to eleven times the batch row cap, and `--chunk-rows 0` keeps the original ranges between oversized units.

The kernel is written as a Plonky3 circuit, based on the [SWIRL](https://openvm.dev/swirl.pdf) proof system by OpenVM. This choice has been made because we want to build a bus-centric architecture, which suits well for expression manipulation and term checking.

A declaration is identified by an address: a hash of its name and its value, binding also the addresses of everything it mentions. Checked declarations are inserted as leaves of a Merkle tree. To check a theorem from a VLean proof, a user computes its address from the Lean export, looks at its axiom list, and verifies a Merkle path to the proven root.
