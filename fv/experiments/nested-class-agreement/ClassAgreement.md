# Nested class agreement census and bridge

## Coverage tradeoff

The all-entries signature comparison would reject **`Layers`** in
`tests/lean/NestedAdmission.ndjson`. The existing circuit and con-leche accept
it. The pinned Rust proving example verified `Layers.rec_1` with zero imports
and 147 admissions in its dependency closure. The verified-mode functional
con-leche checker independently printed `OK` for `Layers`. Its two
`List.cons` entries at `List (List Layers)` and `List Layers`
differ at the element field: the normalized leaf heads are `List` and
`Layers`. Unlike the `Nat`/`N` keys, these keys need not be grouped into the
same con-leche class. The conservative comparison nevertheless tests that
pair. This loss of completeness is now authorized. The raw `Admits` relation remains
unchanged; `StrengthenedAdmits` additionally requires the copied-field comparison,
literal public metadata and literal major binders. The running
[added-premise table](AddedNestedPremises.md) records the circuit work,
evidence and exclusions for each check.
Nested steps are still outside `Covered`, pending the general model proof.

The comparison rejects the negative control `W T Nat` / `W T N` for the
expected reason. The specialized `W.mk` recursive-field binder is `Nat` in
one entry and `N` in the other. The positive control keeps `Nat` as the binder
in both entries and passes. The verified-mode functional checker also
installs all three recursors of the positive control. See the [experiment
readme](README.md) for what the kernel-checked negative theorem establishes.

## Census

| Corpus | Files | Exported inductive blocks | Nested occurrences | Repeated source mutual group | Repeated source former | Signature failures |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `tests/lean/*.ndjson` | 33 | 379 | 31 (30 distinct roots) | 2 | 1 | 1 |
| Lean 4.36 `Init` | 1 | 605 | 1 | 0 | 0 | 0 |

Both scans completed in full. `LeftNested`/`RightNested` has auxiliaries
from the two members of one old mutual group, and an auxiliary for `List`.
`Layers` has two `List` auxiliaries. The sole nested `Init` block is
`Lean.Syntax`, with `List` and `Array` auxiliaries, three classes and seven
walked constructor entries. The whole `Init` export has 58,547 declarations.
All exported `numNested` counts matched the number of auxiliary recursors
identified by their outside major heads. No nested export failed to read or
failed the observed public walk.

Reproduce the two measurements from `fv/`. `init_export` is the path to the
Lean 4.36 `Init` export in lean4export NDJSON format. This run used the full
existing export at `/root/vlean-ext/exports/init.ndjson`.

```sh
python3 experiments/nested-class-agreement/CensusKeys.py ../tests/lean/*.ndjson "$init_export"
native=$(lake query con-leche/ConLecheNative:shared)
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 timeout 14m \
  lake env lean --load-dynlib="$native" --run \
  experiments/nested-class-agreement/CensusPublicWalk.lean ../tests/lean/*.ndjson
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 timeout 14m \
  lake env lean --load-dynlib="$native" --run \
  experiments/nested-class-agreement/CensusPublicWalk.lean "$init_export"
```

The first scan reads counts and recursor major heads from the exports. The
second uses con-leche's `reduceMembers` and `checkBlockPass` with a prefix
populated by the exported records and tables. It does **not** claim that the
prefix was accepted by con-leche. It compares all entries for each source
constructor, opening field binders by position. Its signature is the field
mask and, for each recursive field, the leaf head and arity, the binder
telescope, and the indices after discarding free-variable annotations. It
compares neither levels nor the leaf parameters, which K.53′ checks separately
against the callee class. This measures a projection of the public walk. It
is not a measurement of an already wired circuit check on private rows.

The same scan tests a separate sufficient condition for Q1: literal equality
of each instantiated outside result universe with the block sort. That
comparison is too restrictive for nine repository occurrences:
`TwoParameters`, `NestedAxiom`, `LevelZero`, `LevelSame`, `LevelUnit`,
`LevelAbsorb`, `LevelOffset`, `LevelZeroMax`, and `LevelZeroRight`. All passed
the actual public walk including its `Level.isEquiv` check. `Lean.Syntax`, the only nested `Init`
block, had no literal sort difference. The bridge should
transport the circuit's existing positive universe comparison or add a
normalization witness, not require literal equality of the raw levels.

## Proof and remaining bridge

`Proof/Families/NestedK53.lean` isolates the K.53′ checks as
`ClassAgreement fe p rd seeds table`. It applies to each class actually
selected by `classesNfs`, its constructors, the first selected datum,
and the kinds read from its minor. It requires the positional field
telescope and leaf head, arity and indices to agree after erasing
free-variable annotations, and separately requires the positive occurrence
and class-key checks. The field relation is equivalent to successful
`classFieldsAgree`. It does not assert that the class selection or the
other parts of recursor generation succeed.

The proof-side hypothesis `BlockClassAgreement env numParams block`
requires this relation after every successful `readBlock`, `reduceMembers`
and `checkBlockPass`, in the formers-and-constructors environment of the
actual recursor stage. It assumes no `BlockRun` or model. The two
agreements in [ClassAgreementExamples.lean](ClassAgreementExamples.lean)
use the successful stages of the minimal `Layers` export and of the
two-key positive control, both from an accepted prefix. They are facts
about the exported records, not raw `Admits` histories.

The candidate circuit check compares the same signatures on the restored
private constructor copies. It uses binder walks, source-constant and
constructor identity, argument counts, and syntactic equality with positional
variables and erased annotations. It makes no claim that any two keys are
*not* definitionally equal. `NestedClassAgreement.nodes_of_uniform_fields`
proves the local implication to `classNodesAgree` for **any subset** of rows
of one source constructor, if the public signatures are the same and each
recursive leaf passes the positive occurrence and key checks. The subset
lemma proves that `targetMajorNfs` only selects existing rows. These lemmas
do not establish that the check over the restored copies implies the uniform
signatures of the normalized public walk.

The exact open targets are in `Proof/Families/NestedPublicBridge.lean` and
`Proof/Families/NestedClassAgreement.lean`. They are not listed in a challenge.

- **Normalized separation (`WalkedSeparation`).** Derive
  `structUsedLater walked 0 i = false` for each nonordinary field of each
  walked constructor, including copies. `walked` includes the constructor
  result. Shadow formation and typing do not already state this for the
  public normalized telescope.
- **Readback for K.53′ (`nodes_of_uniform_fields`, arguments `walk` and
  `keys`).** For every normal-form row of the datum's constructor, the
  positional field read and telescope peel must produce the datum's erased
  shape. For the selected rows, prove the head occurrence check and the
  positive `targetClassMatch = .ok true` at the recursive leaf. Derive these
  from compilation, typing and syntactic signature comparison, including
  con-leche's normalization and its class pre-pass. Only the implication
  from those facts to agreement is proved.
- **Outside major universe (`OutsideResultUniverse`).** Derive
  `targetOutsideInst ... = .ok (M.nIdx,s)` and `Level.isEquiv s p.resSort =
  some true` at every outside major. The shadow has a common declared result
  sort. Here the subject is the restored public major after type
  instantiation, with a successful bounded checker run.
- **Restoration (`RestoredStreamAgreement`).** Prove successful recursor
  generation and comparison of the public stream after installation of the
  generated recursors. The target asks for both `streamKCheck = .ok ()` and
  `streamRecsCheck = .ok ()`. A class's datum is the first matching entry;
  restoration of its own private copy is not by itself this agreement.
- **Installation and history (`PublicInstallation`, `HistoryExtension`).**
  Obtain `readBlock = .ok shape` and a `BlockRun` for the translated public
  interface. Use the resulting install to construct the next `HistoryModel`
  with all core lookup agreements and with its valuation agreeing on the
  preceding environment. Start the recursor agreement at `recFire`, which
  reads the outside-major pins from the stored public type, then relate
  dropping the index binders to the positional substitutions in
  `recFireComparands`. The final statement also needs to account for
  stored nested records in `Interprets`, not just extend `Covered`.

The trusted additional check is `AllCopiedFieldsAgree` in
`Spec/Rules/Families/NestedAgreement.lean`, required by the nested arm of
`HasNestedChecks` in `Spec/TermAdmission/Strengthened.lean`. It compares all
pairs over the same source former, using restored private fields. It is not
yet proved to imply the complete public K.53′ check: the normalized walk
readback and the positive callee-key matches remain separate obligations.
`StrengthenedAdmits` has the raw history as its first conjunct, so the raw
relation remains available for circuit comparison. The four bridge goals
above are not premises of either admission relation. Taking `BlockRun` as a
premise would skip the bridge and is not an allowed circuit check.

### The repaired proof-side name assignment

The earlier direct installer could not use the former numeric assignment
for every raw nested step, even given K.53′. That assignment, now named
`internal` in the naming reproduction, assigns
`num 5` to the former and `num 7` and `num 8` to the recursors.
Con-leche's `targetRecPins` requires `(num 5).rec` and `(num 5).rec_1`.
`NestedRose.NamingObstruction.agreement` proves that at the explicit
numerically renamed list records, the walk and the selected classes
proceed and K.53′ holds. The selected constructors are Rose's node and
the list's nil and cons. `rejectsNames` identifies the separate recursor
name error. `noInternalInstallationAt` proves

```lean
∀ env, ¬ NestedPublicBridge.PublicInstallation block internal env
```

Reducing the formers preserves their names and never changes the
recursor records, so replacing the explicit list prefix by a model-backed
one cannot fix this pin. The explicit numeric prefix is not claimed to
be a `HistoryModel`. The same raw step installs under the source names.
`suffixInstallation` also installs at the numeric list prefix after
changing only the two new recursor names to the required suffixes.
These results concern the former naming choice, rather than the existence
of a semantic extension. The circuit
verifies all four public Rose records from
[NumericRose.ndjson](NumericRose.ndjson), and con-leche accepts that source
stream.

The proof-side repair is implemented in `Proof/TermAdmission/HistoryNames.lean`
and `NestedHistoryNames.lean`: allocate names for the whole history up front,
use a fresh numerical root for each nested block, and preserve the declared
hierarchy beneath that root. The root bound includes numeric components at
**any** name depth. Injectivity, prefix compatibility and disjointness from
the auxiliary environment are proved. `NestedRoseHistoryNames.checked`
checks the Rose step under this allocator at an explicit list prefix. This
does not show that an arbitrary history-model prefix is accepted by the
public checker. The final install already keeps the checked stream's recursor
types and rule RHSs. Con-leche uses the generated records for comparison
and computes the firing information, so no change in stored syntax is
needed. General readback, public separation, universe comparison,
restoration and the history lookup agreements still need proofs.

## Additional checks needed for the paired comparison

Two independently identified syntax issues required tightening the working
comparison. Both restrictions apply only when a source former has two
copies, so they add no condition to the single-copy Rose witness.

* The erased field variables of a pair must coincide. `LocalsAfter` alone
  permits gaps and does not align positions across different constructors.
  Without this check, shifting depths can make field 0 in one copy compare
  equal to field 1 in the other. The `FieldDepthKeys` reproduction has
  `D (fun a _ => T a)` and `D (fun _ b => T b)` with proof arguments. The
  circuit rules admit this block and con-leche's reader does not. Its
  error is K.53′ at field 2 of `D.mk`.
* `LiteralCopy` requires each compared source constructor to specialize to
  the same raw copy using plain `LInst`, in addition to the raw compiler's
  simplifying `LInstS`. Con-leche substitutes levels literally. In
  `UniverseKeys`, private specialization simplifies two `imax _ 0` field
  universes to zero, while the public walk retains different expressions.
  The circuit rules admit this block and con-leche's reader does not, at
  field 0 of `W.mk`; its outside result sorts agree literally.

`LiteralCopy.publicPiRead` in `NestedTelescopeReadback.lean` proves the literal
specialization read. `NestedRestoredSignatures.copiedFieldsSignatures`
translates the paired restored fields to common positional signatures,
given unique public parameter counts and one shared free-variable
renumbering. Neither theorem identifies these fields with every entry of
con-leche's normalized walk.

The census above measures public walked signatures. It does not construct
private `LiteralCopy` certificates. Only `Layers` repeats a source former
in the repository corpus, and it already fails the signature comparison.
`Lean.Syntax` repeats no source former. No stronger private-certificate
census is claimed.

A further control, `DeltaUniverseKeys`, hides the same universe expression
behind a definition `F`. The circuit verifies `T` with zero imports and
15 admissions; the verified pure checker rejects field 0 of `W.mk`.
Plain copying alone does not prevent simplification during private delta
reduction. The added gate now also requires each compared constructor's
walked fields to equal its declared domains. An independent review checked
that this excludes the delta control and all such private normalization
steps, including erased fields in compared copies. The public paired-walk
projection passes all 31 repository occurrences and `Lean.Syntax` without
adding a corpus exclusion beyond `Layers`. It detects `W.mk` in the delta
control. This still does not prove complete public walk readback.

## Pure inference as a separate bridge obligation

The pinned semantic installer takes `BlockRun` at `pureOps .verified`.
Existing vlean typing soundness gives semantic validity, which is not an
acceptance result for that algorithm. This affects former, constructor,
index and generated-recursor checking in addition to K.53′.

`Proof/Families/NestedLiteralInference.lean` proves a candidate sufficient
condition: finite literal typing derivations imply successful pure
inference. The derivations use lookup, literal universe substitution,
binder opening and exact argument-type equality, with no checker-run
premise. This candidate is currently proof-side only. The associated
`CensusLiteralInference.lean` measured all 31 repository nested occurrences
and the one nested `Init` block, `Lean.Syntax`, with budget 2048 per syntax
walk. It succeeds on every public type and rule body in 28 repository
occurrences and on `Lean.Syntax`. It fails on `SiteRose`, `LetRose` and
`SpecialRose`, which would be excluded by this candidate. This candidate is
not yet wired into either admission relation. Loading a prefix as data is
not evidence that the prefix has been accepted or modeled.

## Premise-free alternatives

An upstream con-leche change could make K.53′ compare fields in context up
to definitional equality, or use the syntactic frame as the datum's class.
Either changes the generated-recursors correctness argument, not just a
Boolean test. A different route would build the private ordinary mutual
model and prove a carrier isomorphism for each auxiliary with the existing
container at the restored parameters. It needs a fixed-point splitting
lemma, transport for constructors and reflexive fields, and transport of
the published iota laws keyed by the old constructors. That is a separate
multi-week proof milestone, not a local replacement for the K.53′ check.
Neither alternative is undertaken here.

## Completed concrete case

The raw `Rose` certificate and both public recursors are witnessed by
`VLean.TermAdmission.nestedRoseWitness`. The auxiliary nil equation fires
in the admitted context on the prior `UserList.nil`, while the private
constructor is not published. `NestedRose.PublicTyping.reachesWithModel`
proves that this exact translated public block has a run, extends the
model of the earlier list environment, and assigns a value at every
published type. It does not assert that every raw or strengthened nested
step preserves the complete history invariant.


## Literal public readings and the completed conditional installer

`CensusSyntacticReadings.py` measures the literal former counts and the
constructor-domain scan for the recursive flag. `CensusPublicMajors.py`
measures the original recursor's former, formal universes and leading
parameters at its major, and the auxiliary recursor's outside head. Both
complete scans passed all 31 repository nested occurrences and the one
`Init` occurrence of `Lean.Syntax` (34 input files, 32 occurrences).
The checks are additional restrictions, not claims about existing Rust
checks. Former telescopes hidden by definitions or lets can be excluded.

```sh
python3 experiments/nested-class-agreement/CensusSyntacticReadings.py ../tests/lean/*.ndjson "$init_export"
python3 experiments/nested-class-agreement/CensusPublicMajors.py ../tests/lean/*.ndjson "$init_export"
```

`HistoryModel.nestedExtensionOfAccepted` now derives every core lookup
agreement, the model extension, exact stored public records and iota
readings, including old constructor keys and auxiliary firing levels and
parameters. Its inputs still include acceptance by the pure checker. The
metadata and major readings discharge the former `nIdx`, `recursive`,
`fire`, `domain` and `PlainMajor` residuals; none is silently assumed.

The remaining acceptance proof is being built from finite public syntax
and literal typing certificates. Actual pure-checker equations are proved
for the former, constructor and index-sort stages, for inert whnf and
container key readings, and for stream comparisons when generated terms
equal the published terms literally. The public positivity/table and
generator correspondence are still open. No checker-acceptance premise
was added to either admission relation.
