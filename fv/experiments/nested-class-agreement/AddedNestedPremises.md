# Added nested checks and circuit work

The owner has selected the finite public certificate as the planned replacement
for the circuit's nested admission. Rust still implements the private
compile/check/restore path. Until that replacement lands, the public certificate
is a specification of planned circuit work, not a faithful transcription of the
current nested rows. The migration and general soundness proof are in progress;
`Covered` has not yet been extended.

The owner has authorised conservative restrictions, including the loss of
`Layers`. These restrictions have not been implemented in Rust here.
Measurements of exports do not construct private Lean certificates.

## Checks currently required by the strengthened relation

| Check and exact Lean definition | Circuit work | Repository and Init evidence | Purpose |
| --- | --- | --- | --- |
| `NestedAgreement.lean:AllCopiedFieldsAgree`: equal recursive mask, erased recursive telescopes, leaf head and leaf indices for every pair over one source former | Walk each pair's private constructor opening, restore its recursive fields using the existing restoration judgments, and compare the resulting syntax after ignoring fvar type annotations. Read the callee's public parameter count before dropping its parameters. A new pair-validation rule is needed; no negative conversion judgment is used. | Public-walk projection: 30/31 repository occurrences and `Lean.Syntax` pass. `Layers` fails. `W T Nat` / `W T N` fails; the constant-domain positive control passes. This is not a census of complete private `AllCopiedFieldsAgree` derivations. | Conservative sufficient condition for K.53′; it intentionally compares pairs con-leche may keep in different classes. The implication still needs public walk provenance and positive leaf-key matches. |
| `NestedAgreement.lean:AllCopiedFieldsAgree`, `ca.fields.map eraseFieldAnnotations = cb.fields.map eraseFieldAnnotations` | Compare the fields' local depths by position using existing list walks. No typing or conversion call is needed. | The public census already opens fields at shared positions. The `FieldDepthKeys` control shows why comparing independently chosen raw depths would be insufficient. No separate private-layout census is claimed. | Makes the comparison positional; closes the independently shifted-depth case. |
| `NestedAgreement.lean:LiteralCopy` for both compared constructors | Reuse **plain** `LInst`, `PiTail`, `Inst`, `ClosePi` and `CloseLam`, and compare the resulting raw constructor with the existing simplifying copy. These judgments already exist. Add rule variants that require the extra derivations. | The `UniverseKeys` control distinguishes plain and simplifying copies. Full private literal-copy evidence has not yet been measured. | Prevents plain public level substitution from being identified with simplifying private substitution. |
| `NestedAgreement.lean:AllCopiedFieldsAgree`, `ca.walked = ca.domains` and `cb.walked = cb.domains` | Compare two existing field lists syntactically. No reduction derivation is needed for this added check. | On all 31 repository occurrences and `Lean.Syntax`, the public projection adds no exclusion beyond `Layers`. It detects `DeltaUniverseKeys` at `W.mk`. The projection compares specialised declared fields with walked fields, not private layouts. | Prevents delta, beta and let normalization inside the compared private fields from changing the signature. It also excludes erased fields in compared copies. |
| `NestedReadings.lean:PublicReadings.formers` | Walk each original former's literal Pi telescope; require a final sort and exactly `numParams + numIndices` binders. Reuse Pi-tail/list/count judgments with new publication premises. | `CensusSyntacticReadings.py`: all 31 repository occurrences and `Lean.Syntax` pass. | Supplies the exact index count used by the public recogniser and lookup agreements. Excludes definition-headed or let-headed former telescopes accepted by other routes. |
| `NestedReadings.lean:PublicReadings.recursive` | Scan declared constructor Pi domains for original former constants, including projection owner names and fvar annotations, then compare the Boolean flag. A syntax-walk rule variant is needed. | Same complete census: 32/32 pass. | Aligns the published recursive flag and the public structure/eta metadata. |
| `NestedMajors.lean:PublicMajors.original` | Read a literal `PiTail` and `Spine` at each original major; compare the former, its universes and the leading parameter bvars. All constituent judgments exist. | `CensusPublicMajors.py`: all 31 repository occurrences and `Lean.Syntax` pass. Rose is also proved as a strengthened history. | Supplies plain-rule level and parameter comparands. |
| `NestedMajors.lean:PublicMajors.auxiliary` | Read the auxiliary major's literal `PiTail` and constant-headed `Spine`; check that the head is outside the original member list. Reuse syntax and list walks. | Same complete census: 32/32 pass. | Establishes that auxiliary rules fire in nested mode rather than plain mode. |

`NestedReadings.lean`, `NestedMajors.lean` and `NestedAgreement.lean` above
are under `fv/Spec/Rules/Families/`. The requiring arm is
`fv/Spec/TermAdmission/Strengthened.lean:HasNestedChecks.nested`.

## Proof-side candidates, not yet admission premises

The owner has chosen this public certificate to replace the private check.
These definitions remain under `Proof` until the naming-independent trusted
replacement is reviewed and wired. Internal name allocation remains a proof
device and will not be an admission premise. The old private checks above are
retirement notes, not additional requirements of the planned public rule.

| Candidate and current Lean location | Circuit work | Evidence and exclusions | Purpose and status |
| --- | --- | --- | --- |
| `Proof/Families/NestedLiteralCertificates.lean:Typing` | Positive typing tree with exact argument domains, plain `LInst`, `Inst`, `Abs` and constant-type lookups. Reuses all constituent judgments; the literal typing tree needs its own rule variants or a new judgment. | `CensusLiteralInference.lean` at budget 2048: 28/31 repository occurrences and `Lean.Syntax` pass on every public type and RHS. `SiteRose`, `LetRose` and `SpecialRose` fail. This checks inference alone, not agreement with a generated expected type. | Actual pure inference is proved from the tree. The per-stage contexts and eventual added gate are not yet wired. |
| `Proof/Families/NestedLiteralFormers.lean` and `NestedLiteralCtors.lean` | Shared parameter opening, constructor result-head/parameter comparisons, literal field/index typing, and positive level bounds/equivalence. These use instantiation, abstraction, list walks and existing positive level judgments. | No full census of the assembled stage certificates yet. Rose's public constant types have literal typing at their actual stages. | Actual former, constructor and index-sort stage equations are proved. These predicates are not trusted premises yet. |
| `Proof/Families/NestedLiteralWhnf.lean:LiteralWhnf` and `NestedLiteralKeys.lean:SpineTyped` | Syntax heads must be inert; resolve the head as an inductive, constructor or axiom, avoiding Nat operation names. Type each key argument literally against its instantiated domain; use positive level equivalence at outside result sorts. | No complete census of this assembled condition yet. | Proves identity whnf, family key checks and instantiated container readings. Needed for a finite public positivity certificate, not for more exact grouping. |
| `Proof/Families/NestedPublicGenerator.lean:pubGen` and `PubGenCert` | Compute public classes, constructor specialisations, motives/minors, prefix and eliminator rules from finite syntax. Compare published types and RHSs to those generated terms. Add public walk/generation certificate rules; use existing substitution, abstraction, typing and syntactic equality as leaves. | The public generator, exact type/RHS comparisons and literal typing gates pass 27/31 repository occurrences and `Lean.Syntax` (28/32). `Layers` fails uniform shapes and landing; `SiteRose`, `LetRose` and `SpecialRose` fail literal typing, and the latter two also fail a landing check. Every generated type and RHS comparison passes on all 32 occurrences. NumericRose and the constant-domain two-key PositiveControl pass. `DoubleShell` is accepted by con-leche and fails the conservative uniform/landing checks. These are measurements at prefixes loaded as data, not accepted-prefix proofs or complete `BlockCert` witnesses. | Avoids requiring a general shadow-to-public-generator completeness theorem. The actual `genRecCheck` run is now proved from the finite facts, including the row conditions below. The full declaration bridge is in `NestedLiteralOwn.checkDecl_of_cert_envWF`, with only pins and former-environment well formedness outside the certificate; both have independent proof routes. Transport to history environments and the final soundness fold remain open. |
| `Proof/Families/NestedLiteralMatching.lean:KeyMatchLiteral`, `NestedPublicRows.lean:RowP` / `RowMatchLiteral` | Every recorded row is checked against every class/constructor of the same constructor name. Key pairs are literal after canonicalizing parameters and abstracting members, or a transparent nullary alias with its inductive target; universe equality is a positive level-equivalence check. Read unopened erased telescopes, field masks and canonical leaves by syntax walks. New public row-validation variants are needed; no negative conversion judgment is used. | Complete `PublicGenerator.lean --prefix-data` census: these exact positive-pair and row predicates add no exclusion beyond the four named above; `Layers` fails key matching (5/9), recursive telescopes/leaves (7/9) and leaf matching (7/9). `LetRose` and `SpecialRose` also fail the telescope reading. `Lean.Syntax`, Rose and PositiveControl pass. The run loaded all 34 export files as data. It does not construct literal walk derivations. | Supplies actual class selection and K.53′ without a class-agreement assumption. Requiring all same-family keys to match also loses distinct non-convertible keys that con-leche keeps separate (e.g. `W T Nat` and `W T Bool`, even with a constant recursive domain). |
| `Proof/Families/NestedLiteralBlock.lean:BlockCert` and `NestedLiteralOwn.lean:checkDecl_of_cert_envWF` | Finite public former/constructor/index typing, literal positivity root and seed derivations within the reader's fuel budget, generated eliminator equality/typing, stream shape, projection scope and iota-part readings. Existing instantiation, abstraction, typing, occurrence and positive level judgments are the leaves; new public walk and generator rule families are still required. | The measured projections above pass 27/31 + `Lean.Syntax`; **no census of complete `BlockCert` derivations is claimed**. The literal root fuel bound excludes sufficiently deep container telescopes the circuit may admit. The deep WalkFuel1026 Rust run timed out, so no Rust verdict is claimed for that example. | Whole pure declaration acceptance is proved from the certificate, independently of class-agreement or checker acceptance premises. Public source/name transport and the general history extension are still unfinished. |

This proposal **cannot be implemented only by attaching more premises to
the existing private mutual rows**. It needs a public positivity/walk
certificate and public eliminator generation rules. A literal typing
judgment may also be needed. No AIR layout or packing proof has established
that these fit in the three currently free child tables. Reusing the
existing substitution, abstraction, occurrence and positive level judgments
reduces the new work, but does not remove those new public rule families.

## Additional closure measurement

The existing `admission-premise-census` binary was run on all 31 repository
nested occurrences and on the `Init` occurrence of `Lean.Syntax`. All 32
units were accepted and had a nested seal. All 210 recorded private rule
closure observations passed the bvar, fvar and universe bounds. The recorder
reports two observations per minor, so 210 is an observation count, not a
count of distinct rules. This is evidence for a possible future explicit
shadow-closure check; no new closure premise was added from this scan.

The obsolete literal equality check for outside result sorts rejects nine
repository occurrences (listed in `ClassAgreement.md`) and is not an added
premise. Positive level comparison is the working route instead.

## Bounded sample of the existing Mathlib export

The source was the existing 6.3 GB export at
`/root/vlean-ext/exports/mathlib.ndjson`; no export was generated. The completed
sample is its unchanged first 117,995,793 bytes (2,190,585 lines). Its nine
nested blocks are imported Lean declarations, so this is not a measurement of
Mathlib-specific declarations. The same generator/typing/key/row projections
used for the repository census pass on five blocks. This is not a search for
complete `PublicCertificate` or `BlockCert` witnesses, and prior declarations
were loaded as data rather than proved accepted.

| Block | Projection result | Failing gates and their classification |
| --- | --- | --- |
| `Lean.Syntax` | pass | — |
| `Lean.IR.IRType` | pass | — |
| `Lean.PersistentHashMap.Node` | fail | Literal typing: 0/4 recursor types and 0/8 rules. **Stricter syntactic stand-in**: con-leche can infer using conversion; failure here does not establish that con-leche rejects the block. |
| `Lean.PersistentArrayNode` | pass | — |
| `Lean.PrefixTreeNode` | fail | Literal typing: 0/4 types, 0/5 rules; recursive telescope reading: 4/5 rows. These are **stricter syntactic stand-ins** (literal inference and comparison with the declared specialization). Prototype own-landing and self-or-refl diagnostics also fail; those prototype gates are **not fields of the replacement certificate**. No con-leche rejection was established. |
| `Lean.Json` | fail | Exact generated equality: 0/6 types and 0/13 rules; literal typing: 0/6 types and 0/13 rules; recursive telescope reading: 12/13 rows. These are **stricter syntactic stand-ins**. con-leche requires agreement with its generated recursors, but permits conversion in the stream comparison and uses walked field data; our literal output comparison is stronger. Prototype own/self-or-refl diagnostics fail as well. No con-leche rejection was established. |
| `Lean.MessageData` | pass | — |
| `Lean.Elab.InfoTree` | fail | All same-constructor positive key matches: 15/24; row telescope and leaf readings: 21/24; recursive-leaf matches: 18/24. These are **stricter syntactic stand-ins**: con-leche selects matching keys and compares only the selected walked rows, whereas this certificate requires positive matches across every row with the same constructor. Prototype uniform/self-or-refl diagnostics also fail. No con-leche rejection was established. |
| `Lean.Language.SnapshotTree` | pass | — |

All recorded failures above are in our sufficient syntactic conditions or
prototype diagnostics. None independently demonstrates failure of a necessary
con-leche check. In particular, the sample did not run a full, accepted-prefix
con-leche comparison, so it cannot classify these four blocks as rejected by
con-leche. Own-row existence is now derived from the finite root/seed walks;
it is not an additional admission premise. The final certificate uses public
`RowOK` rather than the prototype `uniformB`, own-landing or self-or-refl gates.

The first Mathlib-specific nested block in the same existing export is
`Mathlib.Tactic.Primality.Cert`, at line 12,770,224 (byte 689,814,031). A scan of
the unchanged prefix through that block reached its 14-minute cap while
loading the prefix, before producing a gate verdict. No verdict is claimed for
that block, and no longer scan was attempted.
