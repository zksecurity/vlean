# OpenVM CPU prover

Vendored from [openvm-org/stark-backend](https://github.com/openvm-org/stark-backend/tree/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/cpu-backend) v2.1.0.
The import copies src and both upstream licenses. The manifest expands workspace
dependencies, omits upstream benchmarks and uses the workspace's pinned Git tag
for openvm-stark-backend. The verifier, transcript and recursion circuits still
come from upstream. Compare src against that commit to audit the local changes.

The row-major unit tests import BabyBear directly. Local optimizations consume
the GKR leaves and fold adjacent sibling pairs, use linear-time out-of-domain
evaluation in WHIR, split equality vectors by query block, and parallelize
the independent inverse transforms within each column.
