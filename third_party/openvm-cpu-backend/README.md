# OpenVM CPU prover

Vendored from [openvm-org/stark-backend](https://github.com/openvm-org/stark-backend/tree/a6b4761ad9a098f3a166740d22ad60b96400cd65/crates/cpu-backend) v2.1.0.
The import copies src and both upstream licenses. The manifest expands workspace
dependencies, omits upstream benchmarks, keeps metrics opt-in, and uses the
workspace's pinned Git tag for openvm-stark-backend. The verifier, transcript
implementations and recursion circuits still come from upstream. Compare src
against that commit to audit the local changes. Run
`python3 scripts/check-cpu-prover.py` from the workspace root to check the
backend and SDK sources and compare the shared CPU files with the release.

The row-major unit tests import BabyBear directly. The row-major operations
interpolate by adding the first difference. Local optimizations consume
the GKR leaves and fold adjacent sibling pairs. GKR factors equality into
a running prefix, the variable being sampled and two tables for the remaining
coordinates. WHIR uses linear-time out-of-domain evaluation, splits equality
vectors by query block and hashes the rows of a query together. The device
and commitment code used for local key generation is byte-identical to the
release. Only the proving coordinator uses the main trace committer in
`main_trace.rs`. It fills the release stack layout directly from witness rows,
transposes transformed blocks into the codeword buffer and hashes the
interleaved query groups. WHIR uses base-field transforms on the extension
coordinates when the two fields choose the same root of unity.

LogUp uses the indexed expressions from the generated circuit key. For
interaction j with layout weight e[j], the count node gets coefficient
e[j] and message field k gets e[j] times beta^k. The constant bus term
uses k equal to the message length. The prover sums repeated coefficients
before evaluating rows. The constraint and interaction sums reuse the same
node values. Both GKR inputs and the first round evaluate groups of rows
using the target field packing. The proof still contains separate sums in
upstream order.

For tall, narrow codewords the prover splits the forward transform into
two smaller transforms with a twist between them. The first transform
broadcasts live coefficients through the layers with zero siblings. The
second writes the original query order. Both transforms derive their
roots from the single full-domain generator.
