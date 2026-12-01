# Every compression lookup must bind its digest through the feed-forward message shape

Status: Accepted

## Context

The stock OpenVM Poseidon2 table provides `(left, right, left8(P(left || right)))`: the left
half of the raw permutation, without feed-forward. vlean's hashing uses feed-forward compression
(`DESIGN.md` section 13, item 11). A lookup binds a digest to `compress(left, right)` only if its
message is `(left, right, digest - left)` and the digest sits in eight trace cells of its own. A
port that sends the digest itself, or subtracts the wrong operand, would accept the raw
permutation half or the feed-forward of the other operand. Bus 1 is the stock permutation bus;
only the Poseidon2 table may touch it.

## Decision

An audit reads every compression lookup of the production K key from the keygen constraint
programs:

1. Without a trace, for every lookup port of every AIR, it identifies the eight digest cells `d`
   with `message[16 + i] + message[i] == d[i]` identically. The identity is checked at fresh random
   points, including other next rows and public values, and the digest cells must not feed the
   inputs of their own lookup. Only `poseidon2` may interact on bus 1.
2. On real rows, each port is evaluated on a row of its own with the digest cells overwritten by
   the raw permutation half and by the feed-forward of the wrong operand. The raw half equals the
   digest exactly when the left input is ZERO, and the two operands give one feed-forward exactly
   when they are equal; the test only accepts these coincidences. The first limb of an absorbed
   header is its tag, and the audit reports ports whose tag is not fixed.

## Consequences

A new AIR that looks up compression with a different message shape fails the audit. The audit is
tied to the stock table's message layout.

## Code
- `crates/vlean-circuit/src/tests/feed_forward_audit.rs` (module), `digest_cells`
