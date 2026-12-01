# Export intake validates the raw JSON before typed deserialization can erase or normalize it

Status: Accepted

## Context

The native verifier trusts `vlean-export` to parse lean4export records (DESIGN.md §5.4). The crate uses `serde_json` with the `arbitrary_precision` and `raw_value` features, so that naturals of any size survive parsing. Those features come with costs that matter to a trusted parser:

- With `arbitrary_precision`, `serde_json` represents a number internally as a single-entry map keyed by `$serde_json::private::Number`. With `raw_value`, it uses `$serde_json::private::RawValue` the same way. An input object that contains one of these keys can be read back as a synthetic scalar rather than as the object it is. An adversarial export could then make two different texts decode to the same value, or hide fields.
- Typed deserialization (`#[derive(Deserialize)]` into `Line` and its records) normalizes number spellings and silently drops fields that the record types do not declare or that `Line` erases.
- Different spellings of the same export must not reach different addresses, and an export field that the kernel statement encoding ignores must not be able to smuggle content.

## Decision

Intake works on the record's actual JSON structure first and only then deserializes into typed records:

1. `vlean_export::json::parse` builds `Value`s with its own visitor, which decodes each nested object or array from its own raw text. It rejects the two reserved `serde_json` keys at every depth and rejects duplicate keys. It also caps nesting depth at 127.
2. `parse_record` requires exactly one known record kind per line, with the expected number of top-level fields.
3. `fields` applies a per-kind allow-list to declaration and term objects (and recursively to the `types`, `ctors`, `recs` and `rules` rows of an inductive). Exporter metadata (`meta`) and `mdata` payloads are not allow-listed, because they never enter the kernel statement encoding. Reducibility hints are an allowed `def` field.
4. `check_numbers` checks every JSON number token on its original spelling (`canonical_nat`: ASCII digits, no leading zero except `0`) before typed deserialization can normalize it. Every numeric token in the record schema denotes a natural. A malformed hint keeps its own diagnostic.
5. Optional fields that `Line` later erases, such as binder `name` on `lam`, `forallE` and `letE` and the `all` list of `def`, `thm` and `opaque`, still have their schema types checked (`u32` ids). Erasure does not make them free-form.
6. `Validation::check_parameters` compares each constructor's raw table index (`c.name`), owner and `cidx` against the membership derived from the owners' `ctors` lists, not just the resolved structural name. The importer later uses these table indices to retrieve the owner's constructor record, so two table ids spelling the same name must not be interchangeable.

## Consequences

- Inputs that `serde_json` would otherwise accept, such as reserved keys, duplicate keys, non-canonical numerals, unknown fields and mistyped erased fields, are rejected with specific errors.
- Parsing builds each nested value from its raw text, which costs extra work per line compared with a single `serde_json::from_str`.
- New record fields must be added to the allow-list in `fields`, or intake rejects real exports.
- Metadata payloads remain unconstrained beyond number spelling. This is safe only while they stay out of the statement encoding.

## Code
- `crates/vlean-export/src/json.rs` `parse`, `Node`
- `crates/vlean-export/src/lib.rs` `parse_record`, `fields`, `check_numbers`, `canonical_nat`
- `crates/vlean-export/src/validation.rs` `Validation::check_parameters`
