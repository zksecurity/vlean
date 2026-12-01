# Pinned names and addresses are matched by first-limb selection and full comparison

Status: Accepted

## Context
Kernel-reserved names must carry their pinned Init addresses on every slot (DESIGN.md section 5.5), and the `reduce_nat` primitives are recognised by their pinned addresses (`NatOp`, `docs/rules.md` section 7.4). Comparing every slot against every pinned digest in full would cost one eight-limb comparison per candidate per row.

## Decision
The first limbs of the pinned names (`vlean_hash::reserved::reserved_names`) are pairwise distinct, and so are the first limbs of the pinned primitive addresses; construction asserts this. The slot store compares only the first limb against each candidate, which selects at most one candidate, copies that candidate's full name (and address) into witness columns, and then compares the entire eight-limb digest. A slot whose first limb collides with a pinned one but whose full name differs is therefore not restricted, and a slot with the full pinned name must carry the pinned address.

## Consequences
The cost is one first-limb equality per candidate plus one full comparison per row. Adding a pinned name or primitive whose first limb collides with an existing one fails at construction and requires another selection key.

## Code
- `crates/vlean-circuit/src/store.rs` `slot_air` (reserved-name check), `nat_primitive_class`
