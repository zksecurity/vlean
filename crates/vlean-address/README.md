# vlean-address

Content addresses of Lean declarations, computed from a
[lean4export](https://github.com/leanprover/lean4export) file.

An address binds the declaration's name, its statement and everything the
statement refers to. [VLean](https://github.com/zksecurity/vlean) proofs certify
that same identifier. You can use it to index declarations without installing
Lean or running a prover.

```rust,no_run
use std::{fs::File, io::BufReader};
use vlean_address::{Export, Name};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let export = Export::read(BufReader::new(File::open("PhaseA.ndjson")?))?;
    let mut resolver = export.resolver();

    let theorem: Name = "useAxiom".parse()?;
    println!("{}", resolver.address(&theorem)?);
    Ok(())
}
```

With [`examples/PhaseA.ndjson`](examples/PhaseA.ndjson) this prints

```text
2a3d5bec1dde274222c5018607d2fb025e3d44ca2b9a623b4b91f0dc576d0fe3
```

Use these 64 lowercase hex digits as the key. `resolver.resolve(&name)`
returns the same address together with the kind of the declaration, its info
digest and the inputs of both hashes.

To try it on a file:

```text
cargo run --example address -- examples/PhaseA.ndjson useAxiom
```

## What an address means

- It covers the type and, for definitions and opaque constants, the value.
  Two proofs of the same named theorem give it one address.
- It says which declaration is meant. Computing it does not type-check the
  declaration and does not show that a proof exists.
- The resolver hashes the VLean scope, address scheme version and Lean release
  into every declaration address, including each dependency. The outer
  preimage returned by `resolve` includes those fields.
- Given the address half of an opening, use
  `Address::from_preimage(tag, fields, payload)` to check the domain and
  recompute the address. Compare it with the key you expected.
- Parsing an `Address` checks the digest encoding only. To check a declaration's
  identity, compare against an address computed from a trusted export or
  verify a VLean opening. The crate constants `ADDRESS_SCOPE`, `ADDRESS_VERSION`,
  `LEAN_VERSION` and `LEAN_GITHASH` describe the resolver.

The encoding is specified in VLean's
[`docs/hashing.md`](https://github.com/zksecurity/vlean/blob/main/docs/hashing.md).

## Versions

| Component | Supported value |
|---|---|
| Address scheme | `vleanaddr`, version 1 |
| Lean release | 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Export format | lean4export 3.1.0 |
| Minimum Rust | 1.100 |

The hash uses Poseidon2 over BabyBear from Plonky3. The hash crate pins its
Plonky3 dependencies to `=0.4.3`. If your project also uses these crates in
the 0.4 series, its version requirements must allow 0.4.3.

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
