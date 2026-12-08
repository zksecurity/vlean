# Nested rules at 0e63d942

This table maps the raw term-level relation wired into `Admits.nested`.
It is intentionally outside `Covered` at this stage. Left-hand entries
are the 54 `nested-*` entries in `docs/rule-fields.json` plus
`adm-nested-block`. Rust paths are relative to
`crates/vlean-circuit/src/rule/`. The reference replay sits under
`crates/vlean-refcheck/src/ranked/nested`, with the specification fold
in `nested/spec.rs`.

| Catalog rule | Lean counterpart | Rust location |
| --- | --- | --- |
| `nested-copy-type` | `CopyOne.former`, `Specialize`, `SourceAvailable.formers` | `nested.rs:72–140` |
| `nested-copy-ctor` | `ScanCopies.next.specialized`, `Specialize`, `SourceAvailable.ctors` and `ChildName` | `nested.rs:72–140` |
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
| `nested-ctors-nil` | Empty prefix of `ScanCopies.next.specialized` | `nested/group.rs:104–155` |
| `nested-ctors-step` | `ScanCopies.next.specialized`, `SourceAvailable.ctors` | `nested/group.rs:134–155` |
| `nested-ctors-seal` | `ScanCopies.next.specialized`, `CopyOne.ctorCounts`, `CopyGroup.arities` | `nested/group.rs:104–133` |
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
| `adm-nested-block` | `Certificate.publication`, `Admits.nested`; no seal-rank or single-use bus | `nested/publish.rs:196–241` |
| `nested-publish-type` | `Certificate.originalNames`, `.formers`, `.recursors`, `PublicBlock.published` | `nested/publish.rs:275–416` |
| `nested-publish-aux` | `Certificate.auxNames`, `.count`, `.recursors`, `PublicBlock.auxTypes`, `.published` | `nested/publish.rs:275–416,525–555` |
| `nested-publish-ctor` | `Certificate.constructors`, `.restored`, `PublicBlock.published` | `nested/publish.rs:417–521` |
| `nested-publish-rule` | `Certificate.recursors`, `.restored`, `PublicBlock.published` | `nested/publish.rs:417–521` |

Related catalog and structural checks outside those 54 entries include
`block-type` (`nested.rs:12–38`), `scope-clear` (`nested/map.rs:4–34`),
`template-absent-{nil,step}` (`nested/group.rs:4–29`),
`nested-name-{component,chunk}` (name AIR in `crates/vlean-circuit/src/names.rs`,
not the nested judgment catalog), and the shared `FamilyType`, `FamilySeal`,
`CtorOf`, spine, occurrence, level-instantiation and binder operations.

## What the term mirror retains

* `sourceGroups` projects complete published groups in order, and
  projects only the public originals of an earlier nested block. Rust
  recovers that data from the group opening. The modeled prefix contains
  only earlier admissions. `Admits` has no import step, so an imported
  container is not a source group in the history. Source constructor
  identity includes its ordered owner, type and numeral-or-string child
  spelling.
* Discovery expands a structural prefix of an ordered worklist.
  Closed constructor-list recipes, not the discovery's choice of
  local depths, link copies to the later scan. Projection owners and
  free-variable annotations participate in the private-scope check.
* The global name controls include the reserved `_nested` root,
  anonymous and scoped former checks, unique public names, and the
  actual decimal auxiliary suffix bound. The history checks protected
  names using the existing authenticated identities.
* `shadowChecking` makes the prior private seal's facts available
  during public checking. The public stage supplies constructor and
  recursor types but none of the new public iota, constructor or
  inductive data. A successful step publishes all public records at
  once. A shadow leaves only privacy observations, not a public type,
  constructor, recursor, or rule.
* `MutualFamily` on the shadow uses its raw guards. The existing
  ordinary mutual theorem still uses formed annotations, formed
  indices and walked separation. No new model assumption is included
  in raw nested admission.

## Deliberate erasures and remaining correspondence work

The proof is about syntax and terms, not circuit execution. Table
indices used to refer to source declarations become term constant
indices. Batches, ranks, interface-provider keys, hashes, addresses,
axiom-set accounting, one-use bus accounting, and machine width
limits other than the nested recursor name limit are out of scope.
Rank-dependent visibility is represented by distinct contexts.
`sourceTypes` records the prior ConstType read made when a public
auxiliary recursor rule is traced to its copied source constructor.
The corresponding equality on source/group headers still relies
on well-formed earlier context lookups. The model-side wiring is not
a proof of the Rust-to-Lean correspondence or of con-leche acceptance.

`fv/nested-rule-sources.json` pins the nested rule files, the shared
typing, reduction and declaration rules, and the slot, name and
interface checks. It does not pin the Rust recorder or reference checker,
which were used as secondary readings rather than as the rule definition.
The Rust suite exercises the nested AIR on exported records.
The counterexample and positive control are checked separately in
this directory, outside the trusted specification and Proof libraries.

## Independent wired-relation review

An independent reviewer compared the Lean relation at `e706b689` to
the circuit and spot-checked it against the reference replay without
this table. The reviewer hand-traced an unprotected tree through list
discovery, the private mutual family and public restoration. They found
no missing semantic case in the raw rule and confirmed the separation
of the raw shadow flags from the ordinary mutual theorem's added
premises. This is inspection, not a proof of derivability.

The review noted two choices. We keep `sourceTypes` and the restored
constructor's source-spine equality written out. They restate the
authenticated earlier constructor opening and recipe and can later
be factored into derived lemmas. Also, `Fresh` on older declaration
arms describes absence of a public type, not allocation in the circuit
slot table. Someone can reuse a previous shadow index in a synthetic
Lean history through those arms and still see its old expression
privacy bit. A circuit derivation never reuses a slot, so this does not
exclude an actual derivation. We did not change ordinary admission
freshness to model the circuit's allocator in this branch.

A second review tried specifically to make the raw arm vacuous or the
soundness statement overclaim nested coverage. It found neither. It caught
the stale challenge header, now corrected, and confirmed that public typing
must be witnessed in the actual context with the private seal, not a simpler
public stage. It also reiterated the caveat on slot allocation. Shadow names
are not entries of `NewNames`, which models the circuit's public name table,
not the trace compiler's fresh-name choice. A future generalized history
proof needs to handle the abstraction's extra synthetic histories or model
private allocation more precisely before relying on never reusing an index.

The independent reading of `9649f3f3` confirmed that the raw shadow flags
leave ordinary mutual admission unchanged. It found that the Rose
challenge did not then specify the record terms, and that the pin list
and former citation omitted shared sources. The challenge, pin list and
citation now include those details.

### Why the unranked constructor owner needs no staged fact

The circuit's `CtorOf` bus is unranked. An expression judgment still
cannot use a *new* public constructor's owner before the seal. Every
consumer in `Spec/Rules` reachable from staged `Check`, `Infer` or
`Red` also reads a fact whose provider rank must precede that judgment.

| Lean consumer | Required alongside the constructor owner | Rust location |
| --- | --- | --- |
| `ProjectionRows.TypeRow` | `CtorData` and `IndData` | `rule/projection.rs::projection_type` |
| `ProjectionRows.FieldRow` (ordinary and string projection) | `CtorData` and `IndData` | `rule/projection.rs::projection_reduction` |
| `StructureRows.Constructor` (structure equality) | `CtorData` and `IndData` | `rule/structure.rs::structure_constructor` |
| `StructureStep.defeq_unit` | `CtorData` and `IndData` | `rule.rs::equality("unit")` |
| `IotaData`, `IotaCertificate` (ordinary, successor, string and eta variants) | `CtorData`, plus `RecData` through the prefix | `rule.rs::iota` and `rule/constructor.rs::iota_certificate` |
| `IotaStep.red_iota_k` | `CtorData`, `RecData` and `RecK` | `rule.rs::iota`, `iota_k` |
| `GuardAt.stuck_rec_one` | `CtorData`, `IndData` and `RecData` | `rule/guard.rs::stuck_recursor` |

This leaves the declaration-side uses, which are not expression judgments.
`SourceAvailable` reads an earlier group's constructor owner, while
`ScanOriginals` and `RestoreRecord` encode shadow and source constructor
ownership using the ordered member records. The corresponding Rust reads
are in `nested.rs` and `nested/{scan,group,recursor}.rs`. Adding the new
public `CtorOf` facts to `p.staged` and `p.columns` would not open a
new expression derivation.

The separate [class agreement census](ClassAgreement.md) records the
proposed gate, its corpus failures, and the remaining semantic bridge.

## Rose admission witness

`nestedRoseWitness` (proof side, `Proof/NestedAdmission/Witnesses.lean`) asks for a history of exactly two
steps from empty. It names the earlier `UserList` and fixes the complete
public Rose block from `Proof/NestedAdmission/Rose.lean`, including all
types, rule RHSs and constructor keys. It requires the public entries of
all three rules, and checks that the fixed motives and minors make the
auxiliary recursor on the old list's nil return the selected nonempty
list. The proof also checks the rule bodies in the actual staged context.
`Proof/Families/NestedRosePublicTyping.lean` also links this public interface
to the concrete con-leche run, its extending model and all published types.
The example does not produce the general `HistoryExtension` obligation.

The base branch's new public reader now has an `inputNested` arm. It uses
only original public formers and constructors, the ordered public recursors,
and their restored equations. Each auxiliary equation names its earlier
constructor through the history naming. The private shadow contributes no
record to the stream. This keeps the reader total on raw histories without
changing the `Covered` condition. Con-leche's `readBlock` ignores the
`indInfo` metadata in `blockSplit` and identifies outside recursors from
their major types with `recTargetOf`, not a `numNested` field.
`NestedRose.PublicTyping.acceptsPublicTranslation` checks the exact
`inputNested` output at the independently checked list prefix and both
resulting recursor lookups. Ordinary translation is unchanged.
This does not recheck the full `translate` stream from an empty
environment. In particular, rechecking just the translated ordinary
`UserList` fails `targetMajorOf`: the recursor's positional universe
name at the major is not the former's positional universe name. The
proof-oriented list records align the family universe names in the
former and recursor and use a separate motive parameter.

The final review checked that the challenge has no hypotheses, forces
`Admits.nested` for its two-step history, and checks the public auxiliary
rule under the old constructor's key. It also checked the new public
reader's order, counts, name resolution and exclusion of shadow records.
The nil minor was then chosen to return a nonempty list at the same type,
so the result is visibly different from the major premise.
