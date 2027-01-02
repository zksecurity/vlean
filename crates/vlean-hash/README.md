# vlean-hash

This crate implements [VLean's hashing specification](https://github.com/zksecurity/vlean/blob/main/docs/hashing.md)
in plain Rust. It includes the object hash over Poseidon2 on BabyBear, the encodings of Lean
names, terms and declarations, and the addresses pinned to Lean 4.36.0.

`vectors/vectors.json` holds test vectors, with an independent Python checker in
`vectors/check.py`.

To compute the address of a Lean declaration from an export, use
[`vlean-address`](https://github.com/zksecurity/vlean/tree/main/crates/vlean-address).

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
