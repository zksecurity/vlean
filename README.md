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

The planner and proving pipeline produce a four-batch proof from the checked-in PhaseA export. The native verifier authenticates the proof and both public roots under locally generated circuit keys, then checks the theorem against the consumer’s export and axiom policy. Build, prove, resume and verify commands are in [DESIGN.md section 10.14](DESIGN.md#1014-planner-pipeline-and-verifier-implementation-and-measurements-b3).

The kernel is written as a Plonky3 circuit, based on the [SWIRL](https://openvm.dev/swirl.pdf) proof system by OpenVM. This choice has been made because we want to build a bus-centric architecture, which suits well for expression manipulation and term checking.

A declaration is identified by an address: a hash of its name and its value, binding also the addresses of everything it mentions. Checked declarations are inserted as leaves of a Merkle tree. To check a theorem from a VLean proof, a user computes its address from the Lean export, looks at its axiom list, and verifies a Merkle path to the proven root.

Cargo builds in this checkout target the build host's CPU by default. Run these
binaries, including `vlean-verify`, on CPUs supporting the same features. For a portable build using Rust's
default target features, use a separate output directory.

```bash
RUSTFLAGS='' CARGO_TARGET_DIR=target/portable cargo build --locked --release
```

The planner sets `GLIBC_TUNABLES=glibc.malloc.hugetlb=1` for its worker processes
when the caller leaves the variable unset. On Linux with supporting glibc and
transparent huge pages enabled for advised mappings, this asks malloc to use
`MADV_HUGEPAGE` for eligible allocations. Set `GLIBC_TUNABLES=''` to turn the
default off. An existing setting is passed through. Proof verification is independent
of this allocation hint.

To run up to two independent proof workers at once, set `VLEAN_WORKER_SLICE` to
a systemd slice configured with a finite `MemoryMax`. The scheduler reads that
aggregate worker budget in MiB. Two 10 GiB workers require a slice with at least
20 GiB. Each worker also keeps its individual hard memory cap and zero swap.
Set `RAYON_NUM_THREADS` to the total Rayon thread budget. The scheduler splits it
between paired workers. The default scheduler runs one worker at a time.
