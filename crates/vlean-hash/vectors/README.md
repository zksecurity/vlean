# vlean-hash test vectors

`vectors.json` holds test cases for `docs/hashing.md`. Each case has `name`, `kind`, inputs, and
`expect`, the outputs. A digest is a list of 8 canonical integers in `[0, p)`.

`make_cases.py` writes the inputs (`python3 make_cases.py vectors.json`, which drops `expect`);
`VLEAN_BLESS=1 cargo test -p vlean-hash` fills `expect` from the Rust implementation; plain
`cargo test -p vlean-hash` checks it. `check.py` is an independent implementation, written from
`docs/hashing.md` and this file only, that recomputes every `expect`
(`python3 check.py vectors.json`).

## Inputs

- **Reference** to an earlier output: `{"ref": "case_name/field"}`; or a literal digest:
  `{"digest": [8 integers]}`.
- **Level**: `"zero"`, `{"succ": L}`, `{"max": [L, L]}`, `{"imax": [L, L]}`, `{"param": i}`.
- **Expression**: `{"bvar": i}`, `{"sort": L}`, `{"const": [REF, [L, ...]]}` (address, universe
  arguments), `{"member": [role, i, j, [L, ...]]}` (a member of the block being defined, section
  5.2), `{"app": [E, E]}`, `{"lam": [type, body]}`, `{"pi": [type, body]}`,
  `{"let": [type, value, body]}`, `{"proj": [REF, idx, E]}` (structure address, field index,
  term), `{"nat": "decimal"}`, `{"str": "text"}`, `{"mdata": E}`.
  An open judgment operand can also contain `{"fvar": [d, type]}`. Its hash uses
  tag 27, the free-variable level `d`, and the recursively opened type digest.
  In block content (types of inductives and constructors) a `member` with role 0 is the
  self-reference `EXPR_SELF`; elsewhere a `member` is `EXPR_CONST` of the member's address.
- **Lean name**: a list of components, outermost first; a string is `Name.str`,
  `{"num": "decimal"}` is `Name.num`. `[]` is `anonymous`.

## Kinds

| kind | inputs | outputs |
|---|---|---|
| `permutation` | `input`: 16 integers | `output`: 16 integers, `P(input)` |
| `compress` | `a`, `b`: 8 integers each | `digest` |
| `level` | `level` | `digest` |
| `level_list` | `levels` | `digest` |
| `expr` | `expr` | `digest` (normal mode) |
| `judgment` | `code` (1 Check, 2 Infer, 3 Red, 4 DefEq, 5 LvlLeq), `left`, `right`, `kl`, `kr`. Codes 1–4 take open expressions and zero offsets. LvlLeq takes levels and 28-bit offsets. | `left`, `right` operand digests, `address` of the typed fact, `info` (INFO_FACT), `core` using the empty axiom set. See hashing §4.1. |
| `name` | `lean_name` | `digest` |
| `axiom`, `theorem` | `u`, `type` | `address`, `info` |
| `def`, `opaque` | `u`, `type`, `value` | `address`, `info` |
| `block` | `u`, `numParams`, `types`: list of `{type, numIndices, isRec, ctors: [{type, numFields}], rec: {u, type, numIndices, numMotives, numMinors, k, rules: [{ctor: [i, j], nfields, rhs}]}}` | `block`; `rel.ind.i.type` and `rel.ctor.i.j.type` (block-relative digests); `ind.i.address`, `ind.i.info`, `ctor.i.j.address`, `ctor.i.j.info`, `rec.i.address`, `rec.i.info`. A recursor's `numParams` is the block's. A rule's `ctor` names the constructor at position (i, j) of the same block. |
| `nested_block` | as `block`, plus `auxiliary`: list of recursors `{u, type, numIndices, numMotives, numMinors, k, rules}`, where a rule's `ctor` is a position `[i, j]` of the block or a REF to an external constructor's address | as `block`; the auxiliary recursors are `rec.i` for `i` from the number of types on, in list order (`docs/hashing.md` section 9) |
| `quot` | `eq`: REF, `members`: list of `{kind, u, type}` | `package`, `quot.kind.address`, `quot.kind.info` |
| `axset` | `addrs`: list of REF, any order, duplicates allowed | `digest` |
| `core` | `address`, `info`, `axset`: REF | `digest` |
| `leaf` | `core`: REF | `digest` |
| `node` | `left`, `right`: REF | `digest` |
| `empty`, `export_empty` | | `digest` |
| `tree` | `tree`: `"leaf"` (NODE, EMPTY) or `"export"` (EXPORT_NODE, EXPORT_EMPTY); `items`: list of REF | `digest`, the canonical tree |
| `imports` | `items`: list of core REF in occurrence order | `digest`, the counted import fold |
