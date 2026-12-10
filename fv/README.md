# Formal verification

The nested arm of the admission rules states the planned replacement of the
circuit's nested rule, a public certificate. The circuit admits no block
through the nested arm: the kernel-style private pipeline is removed and the
replacement is being implemented. A block that Lean's kernel treats as nested,
such as one with a field `Ignores (VecLike E 0)` where
`def Ignores (_ : Type) := Nat`, can still be admitted as an ordinary family,
with a family recursor, through the erased-field case that the family rules
also have (`RecursiveFields.erased`). Pins on the Rust rule sources only
trigger re-inspection of the mirrored non-nested rules; they are not a mirror
link for the replacement. The owner requires this soundness proof before that
Rust change. The nested premises are in part equations on pure functions of
con-leche (its class reader, recursor type and rule generators,
large-elimination and K checks, firing data and positivity-walk helpers), so
the trusted meaning of the nested rule includes those functions and the
replacement must reproduce them.

## The claim

`fv/Spec/TermAdmission/Challenge.lean` states one theorem:

```lean
theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (ax : AxiomHypothesis V h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))
```

`Admitted Γ` is a history of declarations that the circuit's term rules
(`fv/Spec/Rules`) accept one after another: axioms, definitions, theorems,
opaque declarations, the quotient entries, inductive families and nested
blocks. The conclusion is con-leche's model statement for the translated
history, in every `V` satisfying con-leche's `SetTheory` interface (ZF⁻ with an
ω-chain of Grothendieck universes; neither con-leche nor this project
constructs an instance). Every admitted theorem's statement is inhabited and
every definition equals its value; theorems and opaque declarations contribute
only their types, and the model need not interpret inductive types as least
fixed points. A recursor rule holds where con-leche's reader produces its
equation (it is vacuous otherwise), read through Eq, so the recursor computes
when the history declares the prelude's Eq; `recursorWitness` exhibits rules
that are read and compute. `sorryAx` is not protected: an axiom with that name
still needs a choice, and a definition whose value mentions it is read only at
its type.

`ax` asks nothing when the only axioms are propext, Classical.choice and
Quot.sound at their exact types; for any other axiom it asks for a value of its
type in every model of the earlier declarations that agrees with the earlier
choices. That is stronger than consistency: after an opaque `o : Bool`, the
consistent axiom `o = true` has no value in the models where `o` is false. `accepted` says that con-leche's checker accepts the generated Lean
v4.36 prelude of Nat, Char and String declarations. It is a closed computation
that `fv/verify.py` evaluates with the compiled checker, not the kernel; if it
were false the theorem would say nothing.

Beside it: `soundnessStandard` (only standard axioms), `noFalseType`
(consistency in con-leche's sense) and six witnesses. Five are admitted
histories from the empty context on which `ax` holds: four have standard axioms
only and together use every admission arm, and the fifth chains two
nonstandard axioms. The library witness pins the exact Nat.div, Char, String
and String.ofList declarations, the history and the absence of axioms, but not
the proofs (a theorem's identity binds only its type). The sixth,
`recursorWitness`, exhibits recursor rules that are read and compute in every
model.

Gaps to the circuit: the nested arm (above); imports; and the Lean rules
mirror the Rust by inspection, without a differential test. `Admitted` starts
from the empty context and has no import step, while the circuit installs
imported declarations at rank 0 without re-running any admission premise
(`crates/vlean-circuit/src/boundary.rs`: `import_opening` for their types,
values, addresses and inductive data, `recursor_chain` for their recursor
rules) and, in judgment mode, provides imported Check, Infer, Red, DefEq and
Leq facts with no derivation (`judgment.rs`, `judgment-import-*`), which point
and quotient admission can read. Only family admission and admitted inductive,
constructor and recursor slots require the other mode; imported ones are
allowed in judgment mode. So the theorem covers a proof's history only when every
imported declaration and judgment was itself derived by these rules in an
earlier proof and matched to its export by `vlean-link`; that composition is
neither stated nor proved. The non-nested rules were re-inspected at
`1c75dc83` by two independent audits per rule group; that is still
inspection. The premises marked `-- added:` in `fv/Spec`, added to the Rust by
[PR #66](https://github.com/zksecurity/vlean/pull/66), are enforced by the
circuit; the Challenge header lists where. The claim concerns term-level rules,
not circuit execution, hashing or batch verification.

## Trusted and untrusted

`fv/Spec` is trusted: the rules, the admission relation, the translation, the
reserved records and the generated data files. `fv/Proof` is untrusted and
checked by the kernel. The proof derives the headline from three tiered
model constructions and a proof that every admitted declaration lies in the
widest of their coverage fragments. Those fragments, the tiered theorems and
all other witnesses and controls (per-operation arithmetic and string
histories, family and nested witnesses, rejection controls) are ordinary
theorems in `fv/Proof`.

## Checks

    python3 fv/verify.py            # full check, the highest level of assurance
    python3 fv/verify.py --quick    # development and CI

Both check the trusted import closure and a static guard against file access,
compare the reserved records with the Lean reference exports and con-leche's
pins, regenerate `ReservedNatData.lean`, `ReservedStringData.lean` and the two
certificate data files from `tests/lean/*.ndjson` and compare them byte for
byte, and evaluate `StringCertificate.Accepted`. The full check then runs
`lake comparator` on the challenge and builds and axiom-checks the registered
proof-side theorems in the comparator's sandbox. The quick mode instead builds
`Spec` and `Proof`, compares each challenge theorem's elaborated statement with
the solution's, and checks that the solution's theorems and the registered
proof-side theorems depend only on propext, Quot.sound and Classical.choice.
The comparison of statements is not the comparator: it does not check the
definitions the statements use in an isolated environment, and there is no
kernel replay. CI runs the quick mode; the full check runs locally, at least
once on every change to the trusted text. The
Rust test `cli_hash_matches_all_reserved_pins` hashes the same exports against
the circuit's pin table.

Read the trusted text in this order: `Spec/Rules/Term.lean`,
`Environment.lean`, `JudgmentRules.lean`, `Judgments.lean`; then
`Spec/Rules/Families.lean` and `Spec/TermAdmission/PointDeclarations.lean`;
then `Spec/TermAdmission/Admitted.lean` with `Reserved.lean`; the nested arm in
`Spec/Rules/Families/NestedPublicRelaxedCertificate.lean` and the files it
imports (`NestedPublicData`, `NestedSources`, `NestedLiteral`,
`NestedPublicLayout`, `NestedPublicSites`, `NestedPublicWalk`,
`NestedPublicPositiveWalk`, `NestedPublicNormalization`,
`NestedPublicComparison`, `NestedPublicInference`, `NestedPublicReadings`,
`NestedPublicApartness`, `NestedPublicSelection`, `NestedPublicGenerator`,
`NestedPublicWalkedGenerator`, `NestedPublicStreamComparison`), with
`Spec/TermAdmission/ReservedAutoParam.lean`; then
`Spec/TermAdmission/Translation.lean`, `PublicAxioms.lean` and `Challenge.lean`.
