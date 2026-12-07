# A nested block with no public run in pinned con-leche

Lean 4.36.0 and the Rust circuit accept this declaration, but con-leche
at `f619b39396be03e2a51ee96aa9ff20f9df6f3b78` cannot install the same
public records through `BlockRun`.

```lean
set_option genSizeOf false

inductive W (α β : Type) : Type
  | mk : (β → W α β) → W α β

def N : Type := Nat

inductive T : Type
  | node : W T Nat → W T N → T
```

The example needs only one source constructor and one new constructor.
The enclosing block and both copied formers have result `Type`. The two
keys are closed over the empty parameter telescope. No axioms or private
published records are involved.

## The two readings

* **Rust at `0e63d942496d23864dc9dff1b61137a9c9978954`.** The keys
  `W T Nat` and `W T N` are structurally different. The compiler allocates
  both, and specializes `W.mk` into one recursive function field per
  copy. The function domains are respectively `Nat` and `N`, neither
  of which mentions a shadow former. The exported `T.rec_1` and
  `T.rec_2` eliminate at the two respective majors. The ordinary mutual
  certificate and the restoration checks accept both.
* **Pinned con-leche.** The positivity walk succeeds and records both
  frames. `nestContKey` in `Kernel/Inductives/Positivity.lean` keys them
  structurally. `targetMajorNfs` in `Kernel/Inductives/RecCheck.lean`
  then collects both `W.mk` entries for each class because
  `targetClassMatch` compares the key parameters by definitional equality.
  But `classNodesAgree` in `Kernel/Inductives/GenRec.lean` asks
  `targetK53` to compare the recursive field telescope after erasing
  free-variable annotations, using syntax equality. The domains `Nat`
  and `N` are closed constants, so erasure leaves them unequal. The
  recursor stage rejects field 0 of `W.mk` before comparing the stream's
  RHSs.

As a positive control, changing only the field in `W.mk` from
`β → W α β` to `Nat → W α β` leaves the two distinct keys and both
auxiliary recursors, but the pinned pure checker accepts the resulting
export. The [control source](PositiveControl.lean) and
[export](PositiveControl.ndjson) are recorded alongside the negative
case. The verified-mode pure checker accepts the whole control file
and installs all three public recursors. The check is
`lake env lean --load-dynlib="$native" --run experiments/nested-class-agreement/CheckPositiveControl.lean`
from `fv/`. It is the copied telescope, not the mere existence of
definitionally equal keys, that triggers the rejection.

The rejection also survives adding `W.stop : W α β`, adding an
`α` field to `W.mk`, and exporting a closed witness
`def seed : T := .node .stop .stop`. The current Rust prover verifies
`seed` with zero imports and 15 admissions in the closure. The pinned
checker still rejects `T` at field 0 of `W.mk`. The minimal case above
is used for the kernel proof.

## Reproduce

From the repository root, build and run the existing Rust proving example.
It records and reference-checks the whole dependency closure, proves and
verifies the resulting circuit trace, and checks the public export root
against the importer. Each invocation publishes the selected record from
the same closed batch.

```sh
cargo build --locked --release -p vlean-circuit --example prove_closure
mkdir -p fv/.lake/nested-audit
for name in T T.node T.rec T.rec_1 T.rec_2; do
  target/release/examples/prove_closure \
    fv/experiments/nested-class-agreement/Counterexample.ndjson "$name" \
    "fv/.lake/nested-audit/$name.proof"
done
```

All five reported `verified, 0 imports, 13 admissions in closure`.
The recorder and the replay in this check were built from this worktree,
whose Rust source matches `origin/main` at the commit above.

From `fv/`, check the Lean kernel proof on the same saved NDJSON.

```sh
lake build +ConLeche.Frontend.ExportC:olean +Proof.Families.NestedPublicRunObstruction:olean
native=$(lake query con-leche/ConLecheNative:shared)
lake env lean --load-dynlib="$native" experiments/nested-class-agreement/NoPublicRun.lean
```

The export is decoded into concrete Lean constructor terms during
elaboration. The kernel checks that the preceding `W`, `Nat` and `N`
declarations run from the empty environment, that `readBlock` recognizes
`T`, and that its former, constructor, class and positivity stages
succeed. `exactFailure` identifies the K.53′ error at `checkBlockRec`.
`noPublicRun` proves
`¬ ∃ after, ConLeche.Semantics.BlockRun prefixEnv records shape after`.
The decoder reads the two auxiliary recursors before the original recursor.
`noPublicRunInPublicationOrder` repeats the result after moving the
original recursor first, as in the circuit's publication. Both use only
`propext`, `Classical.choice` and `Quot.sound`.

To regenerate the export with lean4export 3.1.0 built with Lean 4.36.0,
run from `fv/` and set `exporter` to the built executable path.

```sh
mkdir -p .lake/nested-audit
lean -o .lake/nested-audit/Counterexample.olean \
  experiments/nested-class-agreement/Counterexample.lean
LEAN_PATH="$PWD/.lake/nested-audit" "$exporter" Counterexample -- T \
  > .lake/nested-audit/regenerated.ndjson
cmp experiments/nested-class-agreement/Counterexample.ndjson \
  .lake/nested-audit/regenerated.ndjson
```

SHA-256 of the byte-matched export is
`e964d003e021c72165517e06e4e5aa2ec05ff867bc0966ac6159fbf80a8628f8`.

The optional `AuxiliaryRules.lean` checks both auxiliary iota rules,
each applied to the old constructor `W.mk`. Their selected minors
return different naturals. After compiling `Counterexample.olean` as
above, export the two theorems from `fv/`:

```sh
LEAN_PATH="$PWD/.lake/nested-audit" lean -o .lake/nested-audit/AuxiliaryRules.olean \
  experiments/nested-class-agreement/AuxiliaryRules.lean
LEAN_PATH="$PWD/.lake/nested-audit" "$exporter" AuxiliaryRules -- firstRule secondRule \
  > .lake/nested-audit/AuxiliaryRules.ndjson
for name in firstRule secondRule; do
  ../target/release/examples/prove_closure .lake/nested-audit/AuxiliaryRules.ndjson \
    "$name" ".lake/nested-audit/$name.proof"
done
```

The two Rust proofs verified with zero imports and 19 admissions in the
closure. These are computations in the exported declarations, not
witnesses of the Lean admission draft.

## Consequence for the milestone

The missing class agreement is **false** for this legitimate circuit
input. An added premise asserting the current `targetK53` agreement, or
requiring distinct keys to be definitionally distinct, would exclude it.
Neither premise was added. This does not disprove a semantic model of the
block or rule out an installation route that uses different normalization
or con-leche invariants. It disproves the proposed universal bridge to a
`BlockRun` for faithful public records in the checked prefix.

The exact bridge target that fails is the recursor-generation conjunct of
`DeclBlockRun` for the outputs of the preceding stages:

```lean
∃ out, checkBlockRec (m := CheckM) (pureOps .verified)
  (consBlockCtors q.p.nP q.p.ctorGroups q.env₁)
  q.p (blockNestedBit q.p q.kinds) q.params q.tbl.toList q.rd q.cls records
  = .ok out
```

The other bridge obligations were not assumed or discharged:

* Public U4 in `nestCtors` requires `structUsedLater
  (closeTelescope nds hi cur) 0 i = false` for every field whose walked
  kind is non-ordinary.
* After generating a public eliminator, the restored types and RHSs must
  satisfy `streamRecsCheck (pureOps .verified) (mkFEnv
  (consBlockRecsT p₁ 0 out (consBlockCtors p₁.nP p₁.ctorGroups env₁)))
  p₁.recs out = .ok ()`.
* Outside-major universe agreement requires
  `Level.isEquiv sI p₁.resSort = some true` for the sort returned by
  `targetOutsideInst`.
* An installer must still preserve `HistoryModel`, including
  `Agreements` and the old constructor keys and specialized firing
  levels and parameters for auxiliary rules. The draft's original-family
  record is not a storage invariant for the auxiliary recursors.

The next useful direction is to change con-leche upstream to handle
alias-key constructor forms. Either select the datum and comparisons
by a class's own syntactic key with a separately proved correspondence
to the other walked entries, or compare the differing telescopes and
leaf indices up to typed definitional equality and prove what the model
needs from those comparisons. Without changing con-leche, an alternative
is to build the private mutual model and prove a semantic transport
between its copied carriers and the original container families at the
restored parameters. Neither option is a premise on admitted inputs.

At the obstruction checkpoint (`2dc4b860`), the draft was not wired.
The follow-up wires raw nested admission into `Admits`, while
`Covered` still excludes nested declarations. See
[NestedRuleAudit.md](NestedRuleAudit.md) for the raw rule map and what
it does not claim.

`python3 fv/verify.py` exited 0 after merging
`origin/fv-inductive-admission` at `52e8686a`. That checks the existing
challenges, not a strengthened nested-admission theorem. The
standalone obstruction proof was rerun on that merged base.

The independent bridge review supplied the two-key case. Its initial
version had an additional `α` field. The independent evidence review
then checked that the prefix, block recognition, positivity stage and
specific rejecting stage are all witnessed, and caught the export's
non-publication recursor order. The formal reproduction now proves the
failure in both orders. It does not quantify over other representations
of the prefix or over other con-leche checker configurations.

A preliminary pure-checker run covered the six repository
`tests/lean/Nested*.ndjson` exports. It accepted the nested blocks whose
prefixes it could load. It did not load the arbitrary axiom `Element`
needed by `NestedAxiom`, and it also rejected an arbitrary axiom in the
shadow-capture fixture. These observations are not an all-export or Init
census and were not used to justify a premise.

## Positive class agreement and internal naming

`ClassAgreementExamples.lean` checks the exact proof-side K.53′ hypothesis
for the constant-domain two-key control and the `Layers` export, which is
the dependency closure of `Layers` in `tests/lean/NestedAdmission.lean`.
Regenerate that minimal closure from `fv/` with the same exporter:

```sh
mkdir -p .lake/nested-audit
cp ../tests/lean/NestedAdmission.lean .lake/nested-audit/NestedAdmission.lean
lean -o .lake/nested-audit/NestedAdmission.olean .lake/nested-audit/NestedAdmission.lean
LEAN_PATH="$PWD/.lake/nested-audit" "$exporter" NestedAdmission -- Layers \
  > .lake/nested-audit/Layers.ndjson
cmp experiments/nested-class-agreement/Layers.ndjson .lake/nested-audit/Layers.ndjson
lake build +Proof.Families.NestedPublicBridge:olean
native=$(lake query con-leche/ConLecheNative:shared)
lake env lean --load-dynlib="$native" experiments/nested-class-agreement/ClassAgreementExamples.lean
```

`NumericRose.lean` is the public source for the separate internal-name
test. Export `NumericRose -- Rose` the same way as `Counterexample`.
The resulting export has SHA-256
`2f1bc7816eb1c1e929b3aa9d8ea1f04874f067770588acfeb38126b91dfe96db`.
The Rust proving example verifies `Rose`, `Rose.node`, `Rose.rec` and
`Rose.rec_1`, each with zero imports and eight admissions in the closure.
Con-leche's pure checker accepts this public stream. Its rejection in
`Proof/Families/NestedRoseNamingObstruction.lean` is of the *internal
renaming*, not of that export. [ClassAgreement.md](ClassAgreement.md)
distinguishes the two settings and gives the exact failed goal.

## Further paired-field controls

The following sources and complete exports are saved here, outside both
Lean libraries. `CheckControlExports.lean` runs con-leche's verified pure
checker from empty with an empty pin list and stops at the first error.

| Source / export | Circuit result | Pure con-leche result | Purpose |
| --- | --- | --- | --- |
| `FieldDepthKeys` | `T` verified, 12 admissions, no imports | K.53′ at field 2 of `D.mk` | Positional field variables must be aligned across private copies. |
| `UniverseKeys` | `T` verified, 14 admissions, no imports | K.53′ at field 0 of `W.mk` | Plain and simplifying universe substitution can produce different field telescopes. |
| `DeltaUniverseKeys` | `T` verified, 15 admissions, no imports | K.53′ at field 0 of `W.mk` | The universe expression can also be hidden behind a definition. |
| `NoEmptyConstructor` | `DoubleShell.rec_1` verified, 8 admissions, no imports | Accepts the complete export | An optional apartness certificate requiring an empty-container witness would lose this case. |

The first two controls informed the tightened copied-field comparison.
The third is a check on the remaining readback argument, which is not yet
proved. The fourth concerns only the optional refinement; the working
all-pairs comparison already excludes its unequal `Shell.wrap` signatures.
These are checked exports, not additional raw `Admits` witnesses.

Run the functional checker from `fv/`:

```sh
native_library=$(lake query con-leche/ConLecheNative:shared)
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 timeout 14m \
  lake env lean --load-dynlib="$native_library" --run \
  experiments/nested-class-agreement/CheckControlExports.lean \
  experiments/nested-class-agreement/FieldDepthKeys.ndjson \
  experiments/nested-class-agreement/UniverseKeys.ndjson \
  experiments/nested-class-agreement/DeltaUniverseKeys.ndjson \
  experiments/nested-class-agreement/NoEmptyConstructor.ndjson
```

Regenerate each export using the earlier recipe, substituting its module
name and exporting `T` (or `DoubleShell` for `NoEmptyConstructor`). The
source options are part of the saved reproduction. SHA-256 values:

```text
FieldDepthKeys     17e2e34ebd83d10069b1f67cd5dada651af8d2e672261078dd2662f59c603195
UniverseKeys       f7b08048178ce88f0bb772560c3725a3403eda423726057e2eaf6ef5fca7560c
DeltaUniverseKeys  9853f57d59371b537193cc58191219d5acd4c92b68aaf8f0b06202c01eeb3c2c
NoEmptyConstructor a3f7b316dd2360d4bc141360539e152432cdc3277365541bcafe081f13711920
```

The literal-inference candidate and its census are described in
[ClassAgreement.md](ClassAgreement.md). It is not currently a premise of
the raw or strengthened admission relation.
