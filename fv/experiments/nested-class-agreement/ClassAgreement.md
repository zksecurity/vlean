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
pair. This is a proposed loss of completeness, not a change to `Admits`.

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

No new admission premise is in the trusted rule yet. The four checks above
are not hypotheses of `Admits` or of the completed soundness claim. The
current circuit could implement a proved syntactic gate in a separate Rust
change. Taking `BlockRun` as a premise would skip the bridge and would not
be a circuit-checkable gate.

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
