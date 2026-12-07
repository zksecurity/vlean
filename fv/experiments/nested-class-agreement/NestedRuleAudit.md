# Nested rules at 0e63d942

This table is a map of the **existing unwired draft**, not a claim that the
draft is a complete or faithful circuit mirror. The con-leche obstruction
stopped work before promoting the rule to the admission history. Left-hand
entries are the 54 `nested-*` entries in `docs/rule-fields.json`, plus
`adm-nested-block`. Paths in the Rust column are relative to
`crates/vlean-circuit/src/rule/`. The corresponding reference replay is
under `crates/vlean-refcheck/src/ranked/nested`, with the specification fold
in `nested/spec.rs`.

| Catalog rule | Draft Lean counterpart | Rust location |
| --- | --- | --- |
| `nested-copy-type` | `CopyOne.former`, `Specialize`, `SourceAvailable.formers` | `nested.rs:72–140` |
| `nested-copy-ctor` | `CopyOne.ctorTypes`, `Specialize`, `SourceAvailable.ctors`; name test missing | `nested.rs:72–140` |
| `nested-miss-head` | `Miss.nonconstant` | `nested.rs:143–160` |
| `nested-miss-constant` | `Miss.internal`, `Miss.notInductive` | `nested.rs:143–160` |
| `nested-site-short` | `Miss.short` | `nested.rs:163–185` |
| `nested-site-clear` | `Miss.noOccurrence` | `nested.rs:163–203` |
| `nested-site-replace` | `Site.hit` | `nested.rs:163–201` |
| `nested-expand-leaf` | `Expand.leaf` | `nested/expand.rs:12–19` |
| `nested-expand-const` | `Expand.constant` with no original match | `nested/expand.rs:20–40` |
| `nested-expand-shadow` | `Expand.constant`, `Compiler.shadowSlot` with a match | `nested/expand.rs:20–40` |
| `nested-expand-app` | `Expand.app`, `Miss` | `nested/expand.rs:132–196` |
| `nested-expand-lam` | `Expand.lam` | `nested/expand.rs:132–196` |
| `nested-expand-pi` | `Expand.pi` | `nested/expand.rs:132–196` |
| `nested-expand-let` | `Expand.letE` | `nested/expand.rs:132–196` |
| `nested-expand-proj` | `Expand.proj` | `nested/expand.rs:132–196` |
| `nested-expand-reuse` | `Expand.reuse` | `nested/expand.rs:41–130` |
| `nested-group-nil` | Empty prefix of the ordered list in `CopyGroup` | `nested/group.rs:31–101` |
| `nested-group-step` | `CopyGroup.members`, `CopyOne.former` and `.recipe` | `nested/group.rs:31–101` |
| `nested-expand-new` | `Expand.discover`, `CopyGroup`, `CopyOne.key` | `nested/expand.rs:41–130` |
| `nested-ctors-nil` | Empty prefix of `CopyOne.ctorTypes` | `nested/group.rs:104–155` |
| `nested-ctors-step` | `CopyOne.ctorTypes`, `SourceAvailable.ctors` | `nested/group.rs:134–155` |
| `nested-ctors-seal` | `CopyOne.recipe`, `.ctorCounts`, `CopyGroup.arities` | `nested/group.rs:104–133` |
| `nested-visit-nil` | `ScanConstructors.nil` | `nested/scan.rs:19–48` |
| `nested-visit-step` | `ScanConstructors.cons`; source order carried by the copied record | `nested/scan.rs:50–146` |
| `nested-scan-nil` | Empty initial discovered list in `Certificate.compiled` | `nested/scan.rs:150–161` |
| `nested-scan-original` | `ScanOriginals.cons` | `nested/scan.rs:182–228` |
| `nested-scan-aux` | `ScanCopies.next` | `nested/scan.rs:182–243` |
| `nested-scan-finish` | `ScanOriginals.nil`, `ScanCopies.done`, `Certificate.originals`, `.nested`, `.shadowMembers` | `nested/scan.rs:162–181` |
| `nested-restore-plain` | `Restore.plain` | `nested/restore.rs:46–51` |
| `nested-restore-alias` | `Restore.alias` | `nested/restore.rs:52–61` |
| `nested-restore-type` | `Restore.former`, `RecipeInstance` | `nested/restore.rs:62–129` |
| `nested-restore-ctor` | `Restore.ctor`, `RecipeInstance` | `nested/restore.rs:62–129` |
| `nested-restore-app` | `Restore.app` | `nested/restore.rs:130–174` |
| `nested-restore-lam` | `Restore.lam` | `nested/restore.rs:130–174` |
| `nested-restore-pi` | `Restore.pi` | `nested/restore.rs:130–174` |
| `nested-restore-let` | `Restore.letE` | `nested/restore.rs:130–174` |
| `nested-restore-proj` | `Restore.proj` | `nested/restore.rs:130–174` |
| `nested-restore-rec` | `RestoredType` | `nested/restore.rs:30–45` |
| `nested-restore-rule` | `RestoredRule` | `nested/restore.rs:30–45` |
| `nested-map-seal` | `restoration`, `ctorKeys`, `Certificate.headers`, `.hidden`, `.shadowCheck` | `nested/map.rs:52–137` |
| `nested-template-nil` | Vacuous base case of `Certificate.recipes` | `nested/map.rs:36–50` |
| `nested-template-snoc` | `Certificate.recipes` | `nested/map.rs:36–50` |
| `nested-recursor-type` | `RestoreRecord.indices`, `.type`, `.count`, public type scope and bounds | `nested/recursor.rs:25–89` |
| `nested-recursor-rule` | `RestoreRecord.rules`, `ctorKeys`, public rule scope and bounds | `nested/recursor.rs:90–184` |
| `nested-spec-nil` | `PublicBlock.original` header; commitment fold erased | `nested/publish.rs:32–51` |
| `nested-spec-ctor-nil` | Former and constructor count in the corresponding original member; commitment fold erased | `nested/publish.rs:52–84` |
| `nested-spec-ctor-step` | Original constructor list in that member; commitment fold erased | `nested/publish.rs:52–116` |
| `nested-spec-member` | Ordered original members tied to the scan by `Certificate.compiled`; commitment fold erased | `nested/publish.rs:117–169` |
| `nested-spec-root` | Original list and `Certificate.compiled`; commitment fold erased | `nested/publish.rs:170–191` |
| `nested-stage` | Types only in `PublicBlock.staged`; stage link encoded by lexical scope | `nested/publish.rs:251–259` |
| `adm-nested-block` | `Certificate.publication`; no history constructor, no seal-rank or single-use invariant | `nested/publish.rs:196–241` |
| `nested-publish-type` | `Certificate.originalNames`, `.formers`, `.recursors`, `PublicBlock.published` | `nested/publish.rs:275–416` |
| `nested-publish-aux` | `Certificate.auxNames`, `.recursors`, `PublicBlock.auxTypes`, `.published`; suffix bound missing | `nested/publish.rs:275–416,525–555` |
| `nested-publish-ctor` | `Certificate.constructors`, `.restored`, `PublicBlock.published`; metadata agreement needs work | `nested/publish.rs:417–521` |
| `nested-publish-rule` | `Certificate.recursors`, `.restored`, `PublicBlock.published` | `nested/publish.rs:417–521` |

Related catalog and structural checks outside those 54 entries include
`block-type` (`nested.rs:12–38`), `scope-clear` (`nested/map.rs:4–34`),
`template-absent-{nil,step}` (`nested/group.rs:4–29`),
`nested-name-{component,chunk}` (name AIR in `crates/vlean-circuit/src/names.rs`,
not the nested judgment catalog), and the shared `FamilyType`, `FamilySeal`,
`CtorOf`, spine, occurrence, level-instantiation and binder operations.

## Draft differences to resolve before wiring

* The circuit opens the complete earlier group and each constructor's
  identity under the same block commitment. `Compiler.sources` is an
  input to the draft with no link to the admitted history. Lookups in
  `SourceAvailable` do not authenticate the completeness or order of a
  group. The history link must project complete earlier public blocks,
  including the originals of earlier nested blocks, rather than accept
  an arbitrary list supplied with the certificate.
* The draft omits the Rust source-ctor child-name test and the `1..99`
  auxiliary suffix bound. The child test admits numeral children as
  well as string children (a string cannot both contain an underscore
  and end in an ASCII digit). The draft also omits the global reserved
  shadow-name root and other slot/name encodings. These are restrictions
  of the implementations, not semantic bridge assumptions.
* Public uniqueness must include the auxiliary recursor names. The
  draft has a fresh-index condition and prescribes the recursor name
  spellings, but has no `Admits.NewNames` link or within-block name
  uniqueness predicate. Distinct slots alone are not sufficient.
* Rust publishes the original former's index count and original
  constructor's field count out of the selected shadow member and rule.
  The draft stores separate original-member indices and uses them in
  `indData` while the restored recursor reads the shadow count. Tie
  the two explicitly before relying on its publication. The rule reads
  the original constructor field count through `RestoreRecord.rules`,
  using the same ordered position as the original recursor's rule.
* The draft fuses type discovery and all constructor specializations
  into `CopyOne` at the discovery's opening. The circuit checks the
  source constructors later, through `NestedCtorList`, with the complete
  closed recipe tying the two openings. To keep the fused version needs
  a renaming argument for the opening, or the end of the scan needs to
  carry the constructor-copy opening separately.
* The shadow model calls `MutualFamily`, which carries the existing
  formed-annotation, formed-index and U4 assumptions. This is not a
  proof those assumptions are Rust premises. The term certificate also
  needs to represent the private stage, including its scope and
  unusable public reductions, without importing private data into the
  checked public stage. Compare with the staged `withColumns` pattern
  in `FamilyStep.mutual` before using shadow proofs.
* The circuit binds the structural scan and restore observations to an
  exhaustive spec and publication fold and a single-use private seal.
  Ordered lists, explicit term equality, fresh local shadow names and
  scope are the intended replacements. Address information, counts
  carried only by folds, axiom-set accounting, ranks, intervals and
  batch checks are not modeled by the draft. No converse or exact
  correspondence with the physical trace was established.

## Independent rule review

The independent review read the circuit files above and the corresponding
reference replay files. Its draft snapshot included tentative child-name
and suffix-bound checks. It confirmed the numeral-or-string test and
`rec_1` through `rec_99` spellings in that snapshot. Those edits were
not landed after the model obstruction, so the existing draft still
omits both checks.

* `SourceAvailable.data` pins the index counts and group recursive
  flag more tightly than the local Rust copy reads, which carry those
  values as witnesses. With functional lookup data and a projection of
  actual published groups those choices should be recovered, not added
  as model premises.
* `Miss.short` and `Miss.noOccurrence` lack Rust's outside-member
  premise. For an original former this should produce the same result
  as `Miss.internal`. `Miss.notInductive` reads `before.2.isInd`,
  while the circuit reads the fixed slot kind even for the block under
  construction. Equivalence needs a column/stage invariant. In
  particular, one should not rely on inconsistent `isInd` and
  `IndData` observations being impossible in the standalone draft.
* The reviewer agreed on exact leading-parameter equality in
  restoration, the expansion leaf kinds, and the positional list
  replacement for the compiled prefixes. It identified a renaming
  proof, not a new semantic premise, for fusing the two openings
  of a copied constructor's recipe.
* Rust retains previous shadow slots marked private. The draft
  forgets them, so its public scope predicate can differ even if a
  subsequent typing judgment would rule out a reference. The review
  did not establish the latter implication or equality of the recipe
  checking stage in the two presentations.
* Index freshness only checks `constType`. An admission-history
  invariant still needs to rule out stale old data at fresh indices.
  The source projection must include authenticated imports and initial
  layers as prior public groups, not only new declarations in the
  current circuit batch. Each former must occur in exactly one source
  group with its original published order and header.

The reviewer did not find an additional counterexample under faithful
source and stage invariants. Those invariants and the correspondence were
not proved. The review therefore informs a future rule revision without
certifying the current unwired relation.
