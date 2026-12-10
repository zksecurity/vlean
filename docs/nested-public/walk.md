# Nested public certificate: `walk` rules

Rule inventory of the `walk` family, in the format of `docs/rules.md` section 14.1. The schema
of each rule is in `walk.json` next to this file; `crates/vlean-cert/tests/schema.rs` checks
that the two agree.

| Rule | Required base fields by type | Conclusion | Ranked premises in index order |
|---|---|---|---|
| `np-walk-entry-ok` | C: `container, k, parent`; E: `body, head, ty`; EA: `args, block, ds`; N: `arity, first, nf, np` | `NpCtorEntry(block,first,container,k,1,np,nf)` | — |
| `np-walk-entry-none-name` | C: `container, k, parent`; E: `body, head, ty`; EA: `args, block, ds`; N: `arity, first, nf, np` | `NpCtorEntry(block,first,container,k,0,0,0)` | — |
| `np-walk-entry-none-head` | C: `container, k, parent`; E: `body, head, ty`; EA: `args, block, ds`; N: `arity, first, nf, np` | `NpCtorEntry(block,first,container,k,0,0,0)` | — |
| `np-walk-entry-none-short` | C: `container, k, parent`; E: `res, ty`; EA: `block, ds`; N: `arity, first, n, nf, np` | `NpCtorEntry(block,first,container,k,0,0,0)` | — |
| `np-walk-entry-none-kind` | C: `container, k`; EA: `block`; N: `first` | `NpCtorEntry(block,first,container,k,0,0,0)` | — |
| `np-walk-container-start` | C: `container`; E: `ty`; EA: `acc, all, block, ctors`; N: `arity, first, n_idx, nparams` | `NpContainer(block,first,container,0,acc,0)` | — |
| `np-walk-container-keep` | C: `container, k`; E: `entry, ty, x`; EA: `acc, acc_prime, all, block, ctors`; LA: `lnil`; N: `arity, first, first_pc, first_pc_prime, i, n_idx, nf, np, nparams` | `NpContainer(block,first,container,i+1,acc_prime,first_pc_prime)` | — |
| `np-walk-container-skip` | C: `container, k`; E: `ty, x`; EA: `acc, all, block, ctors`; N: `arity, first, first_pc, i, n_idx, nparams` | `NpContainer(block,first,container,i+1,acc,first_pc)` | — |
| `np-walk-container-res-empty` | C: `container`; E: `ty`; EA: `acc, all, block, ctors`; N: `arity, first, first_pc, i, n_idx, nparams` | `NpContainerRes(block,first,container,nparams,acc)` | — |
| `np-walk-container-res-some` | C: `container`; E: `ty`; EA: `acc, all, block, ctors`; N: `arity, first, first_pc, i, n_idx, nparams` | `NpContainerRes(block,first,container,first_pc,acc)` | — |
