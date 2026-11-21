# G5 follow-up: unsealed block-stage rows in a judgment batch

**Commit:** 7d39cb7. I only read source. I did not build or run anything.

**Question.** In a batch with `BatchMode = 1`, can block-stage rows that no seal consumes make K accept something the unsplit check would not?

## Verdict

**No.** A block-stage row without its seal cannot feed anything outside the block machinery. Every block-stage row that provides a constant fact can only exist in mode 0, and the other block-stage rows only feed rows that can also only exist in mode 0.

None of the five judgment buses (Check, Infer, Red, DefEq, Leq) has a block-stage provider. So a judgment export can never be satisfied by a stage row.

K and replay use the same boundary predicate. Both accept unsealed non-seal stage rows in a judgment batch, and those rows are inert in both.

One assumption: the batch mode must be single-valued. That rests on the exports AIR having one valid row, which is the untested T3.

## 1. The two mode gates

- **The mode has one provider.** The exports AIR forces its first row valid and every later row invalid (`boundary.rs:252-253`). That single row provides `BatchMode(mode)` (`boundary.rs:254-256`). Every judgment opening looks up `BatchMode(1)` (`judgment.rs:117`). Any judgment occurrence therefore fixes the mode at 1 for the whole batch.
- **Slot gate.**
  - Every valid slot-store row with rank > 0 and kind IND, CTOR or REC looks up `BatchMode(0)` (`store.rs:384-398`). This holds whether or not anything references the slot.
  - Slot ids are sequential (`store.rs:368`), so a `Slot` record has exactly one provider row.
  - In mode 1, every IND/CTOR/REC slot therefore has rank 0. Rank 0 means imported: it is absorbed through `DeclarationImportOccurrence` and `Imported` (`store.rs:385-393`) and opened against the before root.
- **Seal gate.** `adm-family-block` and `adm-nested-block` look up `BatchMode(0)` (`rule.rs:34-36`).

## 2. Every block-stage provider of a constant fact

These buses are the ones ordinary rules and the boundary consume. I found every provider by grep. Each one hits at least one gate.

`publish_inductive_member` (`inductive.rs:153-181`) does two things that the table relies on:
- it provides Address, ExportCore, Admitted and ConstType;
- it pins `slot.rank = rank` (`:161`), and a ranked row has `rank > 0` (`rule.rs:70`, `inductive.rs:564`).

So whenever a caller fixes the member's kind to IND, CTOR or REC, the slot gate applies.

| Provider (rule) | Constant facts | Gates |
|---|---|---|
| `publish_inductive` in `adm-empty`, `adm-direct`, `adm-direct-prop` (`inductive.rs:107-116`) | IndData, RecData, RecK, plus the member facts | Slot gate. The kinds are fixed to IND and REC at `inductive.rs:45-46`. |
| `direct-nullary`, `direct-unary`, `direct-field` (`inductive.rs:462,481-482`) | RecItem, CtorData | Slot gate (CTOR at `:301`). Also needs `DirectBlock` (`:441`), which only `adm-direct` provides (`:235`). |
| `adm-family-type` (`family.rs:21-42`) | ConstType at `:40` (the provisional fact before the seal) | Slot gate: an IND slot with `rank = last` (`:24-25`). The span `[1, block, rank, last]` requires `0 < first < last` (`rule.rs:1536-1543`), so `last > 0`. Seal gate: needs `BlockDone` (`:33-36`), which is provided only at `family.rs:396` and `nested/publish.rs:235`, both seal rows. |
| `adm-family` (`family.rs:680-707`) | IndData, RecData, RecK | Slot gate (IND and REC at `:460-461`, published at `:705-706`). Seal gate: `FamilyGroup` (`:546-549`), provided only by the family seal (`:378-381`). |
| `family-ctor` (`family.rs:918,952-953`) | RecItem, CtorData | Slot gate (CTOR at `:788`). Needs `FamilyContext` (`:793`), which only `adm-family` provides (`:707`). |
| `nested-publish-type` and `-aux` (`nested/publish.rs:358-382`) | RecData, IndData | Slot gate. IND is fixed at `:367`. REC is fixed through the `NestedRecType` premise (`:266-273`), whose only provider is `recursor.rs:84-87`, which fixes REC at `recursor.rs:52`. Seal gate: the `NestedOuter` chain starts only at the seal's single-use link at i = 0 (`:226-229`). |
| `nested-publish-ctor` (`:456,466-467`) | CtorData, RecItem | Slot gate (CTOR). |
| `nested-publish-rule` (`:429`) | RecItem | The only constant-fact provider that publishes no member itself. Two separate gates: **(a)** the `NestedRecRule` premise (`:389-401`) comes only from `recursor.rs:169`. That rule needs `NestedMaps` (`recursor.rs:27`), provided only by `nested-map-seal` (`map.rs:126`), which needs `FamilySeal` (`map.rs:76-87`), provided only by the family seal (`family.rs:384`). That ends at the seal gate. **(b)** the `NestedInner` chain, `need (i,j)` then `provide_once (i,j+1)` (`:435-452`). Its providers are only `:331-338`, the type/aux seed rows (slot gate), and the ctor/rule rows. Since `j` is a range-checked natural (`rule.rs:62`), the lowest `j` must come from a type/aux seed row, which hits the slot gate. |

The other providers of these buses are not block stages:
- imports: `boundary.rs:129,139,183,195,205,237`;
- point admissions: `rule.rs:1459-1472`;
- quotient admissions: `quotient.rs:41-48`;
- `ctor-parent` (`rule.rs:449-466`): it derives `CtorOf` only from Address records. In mode 1 those are imported, authenticated addresses. It is a reduction helper (`groups.rs:189`).
- `eta-data` (`structure.rs:80-84`): an ordinary ranked rule.

The five judgment buses are provided only by:
- typing: `rule.rs:1014,1128`;
- `leq`: `rule.rs:931`;
- `red`: `rule.rs:1196`;
- `defeq`: `rule.rs:1399`;
- import openings: `judgment.rs:120`.

## 3. Stage rows that can exist in mode 1 are inert

These rows reference no admitted IND/CTOR/REC slot and need no seal output, so they can appear in a mode-1 batch:
- `ctor-field`
- `direct-start`
- the name tables
- `family-fields-*` and `family-hyps-*`
- `open-tele-*`
- nested copy, site, miss, expand, group, ctors, visit, scan, restore, spec and template rows
- `block-type`

They provide only on the following buses, and by grep every consumer of these buses is in `rule/inductive.rs`, `rule/family.rs` or `rule/nested*`. For `OpenTele`, the provider is `rule.rs:1008` and the only consumer is in `family.rs`.
- `CtorField`, `DirectPrefix`, `DirectBlock`, `CtorName`, `FamilyName`
- `Family*`, `BlockDone`, `BlockType`
- `Nested*`, `OpenTele`

Every such consumer that provides a constant fact is gated (section 2).

Their premises may be met by rank-0 imported judgments, but nothing comes out of the block chain. The few general helper relations they also provide (Occurs, IndMember, LocalsAfter, Contains and so on) are structural, and no provider of them depends on the mode.

**Consequence.** If you remove the judgment openings from a trace K accepts in mode 1, what remains is a mode-0 trace with the same constant-fact providers. Replay applies the same predicate: an admitted block member, or one of the two seal rule names (`vlean-refcheck/src/boundary.rs:21-46`). So K and replay agree, and there is no completeness difference.

DESIGN §8.14.5's claim ("This covers orphan seals, helpers requiring completion, direct blocks and private nested copies") holds. The mechanism behind it is checklist item 13 (`DESIGN.md:9022-9029`).

## 4. Tests

- **Mode exclusion, whole admissions.** These tests cover it at the K level:
  - `both_boundary_directions_exclude_block_admissions` (`vlean-refcheck/tests/replay/judgment_boundary.rs:503`);
  - `empty_family_and_nested_seals_exclude_judgment_occurrences` (`:851`).

  The parity harness requires a `BatchMode` imbalance whenever replay gives this refusal (`vlean-circuit/src/tests/judgment_boundary.rs:66-69,100-105`). The slot gate has deletion evidence (M4). In these fixtures both gates fire, so they cannot isolate the seal gate.
- **Seal gate alone.** `seal_without_admitted_slot_data` (`:902`) isolates the seal predicate in replay. I could not tell whether its K side reaches a trace or stops on the harness's silent "boundary witness refusal" branch (`tests/judgment_boundary.rs:128`, the T-note) without running it. No single-deletion evidence for `rule.rs:34-36` is recorded; `g2-independent-verification.md:179` lists only M4 and M8.
- **Seal requirement of stage rows.** This is tested only in mode 0. That is still relevant, because these gates do not depend on the mode.
  - `tests/nested.rs:400-409`: removing publish rows leaves `NestedOuter` and `NestedInner` unbalanced.
  - `tests/nested.rs:502-507`: removing `adm-nested-block` leaves `NestedOuter` and `BlockDone` unbalanced.
  - `tests/nested.rs:511-525`: changing `seal-kind` on `adm-family-type` leaves `BlockDone` unbalanced.
- **No direct test for the unsealed case in mode 1.**
  - I found no test that puts an unsealed stage row which provides a constant fact into a mode-1 batch, with its slots imported so the slot gate cannot fire.
  - I also found no `remove_row` of `adm-family-block`. That family seal is the only gate for `nested-map-seal`, then `nested-recursor`, then gate (a) of `nested-publish-rule`, and the `FamilyGroup` gate of `adm-family`.

## Suggested tests (optional; soundness does not depend on them)

1. A mode-1 trace with an `adm-family-type` row over an imported IND slot (`last = 0`). Expect an `AdmissionSpan` or `BlockDone` imbalance.
2. A mode-1 trace with a `nested-publish-rule` row naming an imported REC. Expect a `NestedRecRule` or `NestedInner` imbalance.
3. A mode-0 `remove_row(adm-family-block)` on a family fixture. Expect a `FamilyGroup`, `FamilySeal` or `BlockDone` imbalance.
4. Settle T3, which this whole argument depends on.

The declined F3 suggestion (`g2-dispositions.md:19`) was to add a `BatchMode(0)` lookup to every stage provider. It is not needed for soundness. The provider with the longest indirect gate is `nested-publish-rule` (three hops to the seal), but it also has the separate `NestedInner` gate.
