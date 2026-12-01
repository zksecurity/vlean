# Bus index 1 is reserved for the Poseidon2 permutation bus

Status: Accepted

## Context
K reuses the Poseidon2 AIR of the OpenVM recursion circuit as its hash table (`vlean_spike::kernel::airs::kernel_poseidon2_air`). That AIR exposes two buses: a permutation bus and a compression bus, constructed with the indices `vlean_spike::kernel::bus::P2_PERMUTE = 1` and `P2_COMPRESS = 2`. K never sends or receives on the permutation bus, but the Poseidon2 AIR still declares interactions on it.

## Decision
K's own `Bus` enumeration skips index 1: `Range` is 0 and `Compress` is pinned to 2, matching `P2_COMPRESS`, and every later bus follows from there. No K rule AIR may use index 1, so the Poseidon2 AIR's unused permutation interactions never meet a K message.

## Consequences
The `Bus` discriminants are part of the verifying key: moving `Compress` or reusing index 1 would either collide with the Poseidon2 permutation bus or desynchronise K from the reused AIR. Any change to the spike's Poseidon2 bus constants must be mirrored in `Bus`.

## Code
- `crates/vlean-circuit/src/air.rs` `Bus` (`Range`, `Compress = 2`)
- `crates/vlean-spike/src/kernel/mod.rs` `bus::P2_PERMUTE`, `bus::P2_COMPRESS`
