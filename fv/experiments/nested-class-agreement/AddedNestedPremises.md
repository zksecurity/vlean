# Added nested checks and circuit work

## Public-rule activation

The activation branch replaces `Admits.nested` with the complete finite public
certificate. It removes the private compile/check/restore definitions and the
strengthened private-history relation from `fv/Spec`, and replaces the old Rose
challenge with a history over the public rule. The copied-field agreement was
a premise of the removed private rule and is no longer an admission premise.
Copies of the private pipeline under `Proof.Legacy` serve only as audit data;
they do not define a trusted admission relation.

Nested admission requires every declared constant name to be unprotected,
matching the reserved-name address gate in `vlean-circuit/src/store.rs:507–527`.
The guard passes all 42 Mathlib targets. It rejects a presentation named `Nat`
with a surplus `UserList Nat` auxiliary class. The executable control tests
this guard with a placeholder auxiliary record; it does not claim that a full
surplus certificate has been constructed.

The sections below retain the earlier investigation and measurements. In
particular, statements about the strengthened relation or an unwired public
rule describe earlier stages, not the activated rule.

## Historical private-rule investigation

The owner has selected the finite public certificate as the planned replacement
for the circuit's nested admission. Rust still implements the private
compile/check/restore path. Until that replacement lands, the public certificate
is a specification of planned circuit work, not a faithful transcription of the
current nested rows. The migration and general soundness proof are in progress;
`Covered` has not yet been extended.

The final replacement must admit every nested block in the existing Mathlib
export, including its Lean core and Init dependencies. The strict public
certificate is proof groundwork; it is not acceptable as the final nested rule
while the core blocks in the sample below fail. `Admits` and `Covered` are
unchanged. The earlier allowance for restrictions applies to exotic controls,
not declarations in Mathlib. Measurements of projections do not construct
complete certificate witnesses.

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
`Mathlib.Tactic.Primality.Cert`, at line 12,770,224 (header starts at byte 689,812,517). A scan of
the unchanged prefix through that block reached its 14-minute cap while
loading the prefix, before producing a gate verdict. No verdict is claimed for
that block, and no longer scan was attempted.


## Full nested-block inventory and bounded measurement plan

`MathlibNestedInventory.py` completed a single streaming pass of the unchanged
existing export in 80.71 seconds, with a 14-minute command cap. It decoded name
records and inductive headers while skipping the expression DAG. There are
**42 nested blocks** (57 original members), across 112,121,231 lines and
6,328,498,566 bytes (SHA-256
`e1b400ff20d16bd0146455dc09a1c984e4c6de7b9507e2a500fcca5f80e4fdfd`).
`MathlibNestedInventory.json` records every block's name,
header byte span, line and declared nested count. These are inventory results,
not acceptance results.

| # | Original members | Declared nested count(s) |
| --- | --- | --- |
| 1 | `Lean.Syntax` | 2 |
| 2 | `Lean.IR.IRType` | 2 |
| 3 | `Lean.PersistentHashMap.Node` | 3 |
| 4 | `Lean.PersistentArrayNode` | 2 |
| 5 | `Lean.PrefixTreeNode` | 3 |
| 6 | `Lean.Json` | 5 |
| 7 | `Lean.MessageData` | 2 |
| 8 | `Lean.Elab.InfoTree` | 6 |
| 9 | `Lean.Language.SnapshotTree` | 4 |
| 10 | `Lean.Meta.DiscrTree.Trie` | 3 |
| 11 | `Lean.Doc.Inline` | 2 |
| 12 | `Lean.Doc.Block` | 8 |
| 13 | `Lean.Doc.Part` | 2 |
| 14 | `Mathlib.Tactic.Primality.Cert` | 3 |
| 15 | `Lean.Compiler.LCNF.Alt`, `Lean.Compiler.LCNF.FunDecl`, `Lean.Compiler.LCNF.Cases`, `Lean.Compiler.LCNF.Code` | 2, 2, 2, 2 |
| 16 | `Lean.Data.Trie` | 2 |
| 17 | `ProofWidgets.Html` | 2 |
| 18 | `Lean.Meta.Grind.Arith.Cutsat.EqCnstr`, `Lean.Meta.Grind.Arith.Cutsat.EqCnstrProof`, `Lean.Meta.Grind.Arith.Cutsat.DvdCnstr`, `Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred`, `Lean.Meta.Grind.Arith.Cutsat.CooperSplit`, `Lean.Meta.Grind.Arith.Cutsat.CooperSplitProof`, `Lean.Meta.Grind.Arith.Cutsat.DvdCnstrProof`, `Lean.Meta.Grind.Arith.Cutsat.LeCnstr`, `Lean.Meta.Grind.Arith.Cutsat.LeCnstrProof`, `Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr`, `Lean.Meta.Grind.Arith.Cutsat.DiseqCnstrProof`, `Lean.Meta.Grind.Arith.Cutsat.UnsatProof` | 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9 |
| 19 | `Lean.Lsp.DocumentSymbol` | 4 |
| 20 | `Lean.AsyncList` | 3 |
| 21 | `Lean.Compiler.LCNF.UnreachableBranches.Value` | 2 |
| 22 | `Mathlib.Tactic.Translate.ArgReorder` | 3 |
| 23 | `Lean.Language.Lean.CommandParsedSnapshot` | 3 |
| 24 | `Lean.Widget.TaggedText` | 2 |
| 25 | `Lean.Widget.MsgEmbed` | 4 |
| 26 | `Lean.Elab.Tactic.TacticParsedSnapshot` | 7 |
| 27 | `Lean.IR.Alt`, `Lean.IR.FnBody` | 2, 2 |
| 28 | `Lean.Elab.Term.Do.Code` | 6 |
| 29 | `Aesop.IndexingMode` | 2 |
| 30 | `Aesop.Frontend.RuleExpr` | 2 |
| 31 | `Lean.Meta.Match.Pattern` | 1 |
| 32 | `Lean.Level.PP.Result` | 1 |
| 33 | `Lean.Elab.Tactic.RCases.RCasesPatt` | 1 |
| 34 | `Lean.Parser.Tactic.MRefinePat` | 1 |
| 35 | `Lean.Parser.Tactic.MCasesPat` | 1 |
| 36 | `Lean.Meta.Match.Example` | 1 |
| 37 | `Aesop.Script.StepTree` | 2 |
| 38 | `Lean.Lsp.Ipc.CallHierarchy` | 2 |
| 39 | `Lean.Html` | 2 |
| 40 | `Lake.BuildTrace` | 2 |
| 41 | `Lean.Lsp.Ipc.ModuleHierarchy` | 2 |
| 42 | `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie` | 3 |

The planned full measurement has three bounded stages:

1. Build dense, disk-backed offsets for name, level and expression records,
   plus a name-to-declaration-offset index. Each pass has a 14-minute cap and
   does not construct all Lean expressions in memory.
2. For each of the 42 target blocks, follow expression/level/name references
   and constant declarations to a transitive dependency closure. Keep each
   whole inductive group, every original header and every selected line in
   original order. Check that every referenced ID and declaration resolves;
   byte-compare retained lines with the existing export. Emit no synthesized
   declaration and perform no normalization during extraction.
3. Evaluate the final relaxed certificate on each closure, with separate
   per-block timing and a 15-minute maximum. Report each component's result
   and the pure checker verdict separately; a projection or a data-loaded
   prefix is not a full certificate witness. Check all 42 blocks, including
   mutual blocks and the private-named handler trie.

No multi-hour checking run has been started. Closure sizes and pilot timings
will determine the cost of the full run, and that estimate will be reported
before scheduling it. The strict gate census remains diagnostic while the
mismatch investigation determines the required relaxations.


## Proved level relaxation and complete runtime inventory diagnostic

`MathlibPublicDiagnostic.lean`, driven by `RunMathlibPublicDiagnostic.py`
and `BatchMathlibPublicDiagnostic.py`, now evaluates all **42** inventoried
nested blocks from the existing Lean/Mathlib build. All six external roots
have existing oleans; no new Mathlib export was generated. Its toolchain is
Lean 4.36.0 at `611c117`, matching the export. Dependencies are translated
and loaded **as data**. This measures the target's actual con-leche check,
not an accepted-prefix model or a full finite certificate witness.
`MathlibLevelDiagnostic.json` records every result and the harness hash.

All **42/42 actual target `checkDecl` calls accept** with the required
literal support declarations present. The first run omitted implicit
String dependencies, which Lean's `getUsedConstants` does not report.
`MRefinePat` and `MCasesPat` were rerun after fixing that harness defect;
both accept. The complete serial run was under the 14-minute outer cap;
the largest block, Cutsat, took 274.7 seconds. Every block had its own
840-second cap in a scope with `MemoryMax=12G` and `MemorySwapMax=0`.

The `proved-level` diagnostic uses exactly
`Proof/Families/NestedLevelCompare.lean:skelCheck`: equality, positively
equivalent sort levels, and recursively related Pi domains and bodies.
`isDefEqCore_skelCheck` proves its actual comparison at every mode,
environment, depth and eagerness. It does not claim that arbitrary
`Expr.lvlEq` implies successful conversion. `NestedLevelInference.lean`
provides the finite inference/spine producers and their soundness.

For the 36 Lean/Lake blocks, the combined **diagnostic projections**
(typing, exact generated recursor type, and all same-constructor positive
key matches) rise from **21/36 to 27/36** with this level comparison.
For all 42, they rise from **24/42 to 32/42**. Typing alone passes **37/42**
with the proved level comparison. These counts do not test generated RHS
equality, `RowP`, complete walk derivations, declaration guards, or the
assembled certificate; **they are not final-certificate pass counts**.
The broader `lvl` probe agrees with the proved sort/Pi fragment on all 42,
so no additional level-comparison fragment is indicated by this run.

`L` below means level equivalence; `K` means filtering rows at distinct
keys instead of requiring them all to match; `W/B` means authenticated
parameter wrappers and head beta; `LIT` means literal typing. These are
restrictions of the current sufficient certificate. Con-leche itself
accepts these blocks. The Json generator must use the walked datum;
the LCNF mutual block also needs wrapper conversion between generated and
published output. K pair counts are actual non-matches, not yet proved
positive apartness certificates. The generated column compares types only.
Mutual blocks are labeled by their first member; all member names are in
the inventory.

| Block | Literal typing | Proved-level typing | Exact generated types | Apart row/class pairs | Needed relaxation |
| --- | --- | --- | --- | --- | --- |
| `Lean.Syntax` | 16/16 | 16/16 | 3/3 | 0 | — |
| `Lean.IR.IRType` | 36/36 | 36/36 | 3/3 | 0 | — |
| `Lean.PersistentHashMap.Node` | 2/17 | 17/17 | 4/4 | 0 | L |
| `Lean.PersistentArrayNode` | 12/12 | 12/12 | 3/3 | 0 | — |
| `Lean.PrefixTreeNode` | 1/13 | 1/13 | 4/4 | 0 | W/B |
| `Lean.Json` | 8/30 | 8/30 | 0/6 | 0 | W/B, walked datum |
| `Lean.MessageData` | 32/32 | 32/32 | 3/3 | 0 | — |
| `Lean.Elab.InfoTree` | 28/28 | 28/28 | 7/7 | 9 | K |
| `Lean.Language.SnapshotTree` | 16/16 | 16/16 | 5/5 | 0 | — |
| `Lean.Meta.DiscrTree.Trie` | 2/15 | 15/15 | 4/4 | 0 | L |
| `Lean.Doc.Inline` | 30/30 | 30/30 | 3/3 | 0 | — |
| `Lean.Doc.Block` | 13/44 | 44/44 | 9/9 | 18 | L, K |
| `Lean.Doc.Part` | 0/10 | 10/10 | 3/3 | 0 | L |
| `Mathlib.Tactic.Primality.Cert` | 3/17 | 17/17 | 4/4 | 2 | L, K |
| `Lean.Compiler.LCNF.Alt` | 21/49 | 21/49 | 0/6 | 0 | wrapper output |
| `Lean.Data.Trie` | 14/14 | 14/14 | 3/3 | 0 | — |
| `ProofWidgets.Html` | 4/14 | 14/14 | 3/3 | 0 | L |
| `Lean.Meta.Grind.Arith.Cutsat.EqCnstr` | 73/185 | 185/185 | 21/21 | 16 | L, K |
| `Lean.Lsp.DocumentSymbol` | 17/17 | 17/17 | 5/5 | 0 | — |
| `Lean.AsyncList` | 3/17 | 17/17 | 4/4 | 0 | L |
| `Lean.Compiler.LCNF.UnreachableBranches.Value` | 16/16 | 16/16 | 3/3 | 0 | — |
| `Mathlib.Tactic.Translate.ArgReorder` | 1/13 | 13/13 | 4/4 | 0 | L |
| `Lean.Language.Lean.CommandParsedSnapshot` | 13/13 | 13/13 | 4/4 | 0 | — |
| `Lean.Widget.TaggedText` | 14/14 | 14/14 | 3/3 | 0 | — |
| `Lean.Widget.MsgEmbed` | 25/25 | 25/25 | 5/5 | 0 | — |
| `Lean.Elab.Tactic.TacticParsedSnapshot` | 26/26 | 26/26 | 8/8 | 0 | — |
| `Lean.IR.Alt` | 39/39 | 39/39 | 4/4 | 0 | — |
| `Lean.Elab.Term.Do.Code` | 17/45 | 45/45 | 7/7 | 6 | L, K |
| `Aesop.IndexingMode` | 16/16 | 16/16 | 3/3 | 0 | — |
| `Aesop.Frontend.RuleExpr` | 10/10 | 10/10 | 3/3 | 0 | — |
| `Lean.Meta.Match.Pattern` | 17/17 | 17/17 | 2/2 | 0 | — |
| `Lean.Level.PP.Result` | 15/15 | 15/15 | 2/2 | 0 | — |
| `Lean.Elab.Tactic.RCases.RCasesPatt` | 19/19 | 19/19 | 2/2 | 0 | — |
| `Lean.Parser.Tactic.MRefinePat` | 2/15 | 2/15 | 2/2 | 0 | LIT |
| `Lean.Parser.Tactic.MCasesPat` | 4/17 | 4/17 | 2/2 | 0 | LIT |
| `Lean.Meta.Match.Example` | 15/15 | 15/15 | 2/2 | 0 | — |
| `Aesop.Script.StepTree` | 12/12 | 12/12 | 3/3 | 0 | — |
| `Lean.Lsp.Ipc.CallHierarchy` | 10/10 | 10/10 | 3/3 | 0 | — |
| `Lean.Html` | 5/16 | 16/16 | 3/3 | 0 | L |
| `Lake.BuildTrace` | 10/10 | 10/10 | 3/3 | 0 | — |
| `Lean.Lsp.Ipc.ModuleHierarchy` | 10/10 | 10/10 | 3/3 | 0 | — |
| `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie` | 1/13 | 13/13 | 4/4 | 0 | L |

## Interfaces isolating the remaining relaxations

These are proof-side interfaces, not additional trusted assumptions. A
`TypingRun`, `NormalizationRun`, `KeyTypingRun` or `CmpSound` theorem is
proved once for the concrete finite judgment; none may become a premise
of admission.

| Component and exact Lean location | Circuit judgments and new rules | Evidence | Reason |
| --- | --- | --- | --- |
| `Proof/Families/NestedLevelCompare.lean:Skel`, `skelCheck`; `NestedLevelInference.lean:levelType`, `levelSpine` | Positive level equivalence at sort leaves; Pi/list syntax walks. Reuse plain level instantiation, substitution and abstraction. New comparison/inference variants must enforce this particular finite equivalence computation; no claim that an arbitrary existing conversion row already proves it. | Proved-level typing 37/42; full projection counts above. Repository final-certificate census pending. | Required for real Mathlib typing, not more exact grouping. |
| `NestedUnarySelection.lean:KeyApart`, `SelectsTable`; `NestedRigidHeads.lean:Apart`; `NestedRigidCertificate.lean:apartCheck` | Positive rigid-head, scope, type and level facts certify non-matching keys; a list walk selects rows. New rigid-apartness and selection rules are needed. No negative conversion judgment is a leaf. | InfoTree has 9 apart pairs, Doc.Block 18, Cutsat 16, Do.Code 6, Primality.Cert 2. Concrete `apartCheck` coverage of these pairs is still being measured. | Replaces the overly strict all-pairs-positive match condition; needed for Mathlib. |
| `NestedSelectedBlock.lean:BlockCertSel`, `NestedSelectedOwn.lean:checkDecl_of_select_prefixWF` | Same public stage/generator rules, but public-row readings only for selected matching rows. Own matching rows follow from root/seed provenance and are not a new circuit premise. | Rose has a complete finite selected certificate and `roseDeclSel`, with only prior `EnvWF`, the read and pins outside it. | Actual declaration-check proof under selection, preserving the public model route. |
| `NestedHeadReduction.lean:HeadSteps`, `HeadNormal`; `NestedTermInference.lean:TermInfer` | Existing beta/let instantiation and literal-basis lookup judgments, with positive derivations for each step. New inference variants select these operations. Literal support must be expressed using authenticated public slots before transport to native names. | Head beta/let normalization and the inference run are proved; a full census of these concrete certificate producers is pending. | Removes the inert-input and six-constructor typing restrictions; needed for Json and parser patterns. |
| `NestedInferredStages.lean:CtorTyped`, `FieldsTyped`; `NestedTypedWalk.lean:TypedWalk`; `NestedTypedRoot.lean:RootCertTyped`; `NestedTypedSeeds.lean:SeedCertTyped` | Same field-sort, occurrence, key and list walks. Typing and normalization use the concrete positive judgments above, with explicit fuel bounds on the public walk. | Actual stage, root, seed and table-row preservation theorems build. | Keeps every subsequent deterministic relaxation local to its leaves. |
| `NestedWrapperCompare.lean:WrapperDef`, `TRigid` | Authenticate the stored wrapper body through `constValue`; instantiate its one universe and contract two beta steps. Reuses value lookup, instantiation, abstraction and positive syntax checks. Wrapper comparison needs a new finite conversion variant. | Actual wrapper comparison is proved at both eagernesses, as required by argument inference. The concrete wrapper/typing census is below; complete-certificate coverage is pending. | Needed for PrefixTreeNode and LCNF; no arbitrary definition-unfolding gate is introduced. |

A first tentative packing is: (1) source/stage metadata and inference
nodes, (2) public positivity, row pairs and key selection, (3) public
generator and output/stream checks. Existing substitution, abstraction,
level and declaration-table judgments remain shared. This is only a
logical grouping, **not an AIR layout or a proof that three child tables
suffice**. All three groups need new rule families. Removing roughly 54
private `nested-*` rules may free more layout space; no packing claim is
made before that layout is designed. The present certificate cannot be
implemented merely by adding premises to the old private mutual check.


## Finite key-selection component measurement

The next run evaluates the proved producer
`Proof/Families/NestedKeySelectionCertificate.lean:selectionCheck`, at
inference fuel 4096 and apartness fuel 128. It uses no `targetClassMatch`,
`isDefEq` or `whnf` call as its acceptance condition; its soundness theorem
constructs `SelectsTable` from positive lookup, type, scope, level and
rigid-head facts. The reference `classesNfs` call is used only to compare
outputs after the certificate producer has run.

This component now passes **42/42** blocks. Across all blocks there are 496
relevant row/class pairs: 445 certified matches, 51 certified apart pairs,
and no missing certificates. Every successful component result has
exactly the same selected rows as con-leche. `MathlibKeyDiagnostic.json`
contains the per-block counts. This is a measurement of one actual finite
certificate component, not the assembled public certificate.

The first run missed six pairs in the Cutsat mutual block. They compare keys
containing `Prod Expr (Prod Int EqCnstr)` and `Prod FVarId UnsatProof`, in
both directions, in Array and List classes. Nested Prod types need the
same positive level equivalence already proved for the main typing
judgment. `NestedRigidHeads` now takes a positive typing interface and
the finite apartness producer instantiates it with `InferWith levelCmp`
and `levelType`. All sixteen Cutsat apart pairs certify. No false
conversion verdict is assumed to fill the gap. Four subprocesses in the
second run hit missing artifacts during a dependency rebuild; rerunning
those four after the build finished completed all 42 successfully.

The selected-block proof now derives matching own rows from the finite
root/seed walks. `NestedSelectedOwn.checkDecl_of_select_prefixWF` needs
only the finite certificate, public reader equation, recursor pins and
prior `EnvWF`. `NestedTypedBlock.checkDecl_of_typed_prefixWF` extends that
proof to an arbitrary concrete positive typing and normalization judgment.

## Lowering review follow-ups

An independent read-only review of the relaxed design confirmed these
remaining source-view obligations before the trusted draft can be wired:

- Literal leaves must use authenticated prior-context Nat/String slots.
  Numeric positional names cannot satisfy native-name `natLitStored` or
  `strLitStored`. `NestedNativeLeaves.LiteralAt.translate` proves the
  direct translation from existing address/type/support facts, using the
  old model and keeping its support through the stage.
- General definition entries need positive type/body bounds, definition
  kind, non-operation/non-eliminator facts, and a same-provider
  `constType`/`constValue` pair. `NestedGeneralSources` proves the target
  lookup, specialized body correspondence and wrapper shape. The current
  trusted source table still has only nullary aliases.
- View-level `constsResolve` checks on constructor domains, projection
  bodies and rule binders must become literal-aware positive resolution
  or follow from the corresponding inference certificate. In particular,
  native literal lookups cannot be evaluated in the numeric view.
- If generated recursor types differ from stream types, generated rules
  must be typed in a view containing the computed generated types, as
  `classFeR` does. Both stream/generated types need their own typing and
  finite conversion certificates. Stream rule comparison uses generated
  recursors with their rules; publication still installs the stream
  records.
- Annotation-consuming iota readings need an authenticated positional
  reading of the annotation roles and the inhabited second-argument
  witness, or a separately measured exclusion. The current numeric-view
  iota gate only covers the plain level-equality branch. This is a real
  lowering obligation for the LCNF wrapper case.

The current admission fragment also lacks a reserved `autoParam` record
and excludes it from `Covered`; this is an existing prefix limitation,
separate from public nested certificate completeness. It has been reported
to the coordinator. No role column, protected authentication change,
`Admits` change or coverage extension has been introduced for it.
`scopeNestedName` preserves string suffixes. The local Lean 4.36
environment confirms that `Lean.Syntax.missing` is a constructor of
`Lean.Syntax` (zero parameters and fields), and that the former has two
nested families. Both are owned by the same nested declaration, so the
scoped constructor name is the scoped former followed by `.str "missing"`.
An earlier claim that this entry was a point with a numeric fallback was
incorrect. No extra name assignment is required for this witness.

## Concrete typing and walked-generator components

`MathlibTermDiagnostic.json` records all 42 blocks at the finite
`NestedTermCertificate.termType` producer, before adding head-beta/zeta
comparison and the alias/Pi comparison extension. It covers formers,
constructors, published recursor types and rule bodies, and outside keys
at their actual checking stages. Generated rule bodies are typed in the
environment containing the computed generated recursor types. Implicit
Nat/String support is loaded when literal nodes require it.

At that revision, **37/42** blocks pass every measured typing leaf. The
five failures are `Lean.PrefixTreeNode` and `Lean.Json` (argument types
that head-beta-reduce), `Lean.Compiler.LCNF.Alt` and its mutual mates
(wrapper differences inside minor-premise Pi types), and
`Lean.Parser.Tactic.MRefinePat` / `MCasesPat` (the nullary
`Lean.SyntaxNodeKind` alias against `Lean.Name`). Positive head-step,
alias and Pi-telescope comparison proofs are now available; their
producer measurements are a separate subsequent run.

Feeding the generator a certified walked datum removes the Json and
PrefixTreeNode syntactic-output mismatch: **41/42** blocks have exact
generated/published types and right-hand sides. The sole remaining block
is the LCNF mutual block, with 0/6 types and 0/22 right-hand sides equal.
Its generated types themselves are typed by the finite producer (6/6).
Conversion and annotation-consumption certificates remain necessary
there. The diagnostic obtains selected rows from the reference checker
to isolate this generator component; it does not certify their
provenance or establish a complete public certificate.

`MathlibExtendedDiagnostic.json` is the next complete component run at
`NestedExtendedComparison.termTypeExtended`: **40/42** blocks pass every
typing leaf. PrefixTreeNode, Json and LCNF now pass, the latter with 53/53
typed items. Both parser blocks still fail. The simple `SyntaxNodeKind`
alias against `Name` is accepted; the next mismatch is `List
SyntaxNodeKind` against the nullary definition `SyntaxNodeKinds`, whose
value is that applied family type. Extending the same authenticated
one-sided alias unfolding from a constant target to a rigid application
is in progress. This run also checks the exact Spec `literalSite`
function: all 42 blocks still pass, with 519/519 fields. These are
component counts, not acceptance counts for the assembled certificate.

## Explicit checker-operation audit

`MathlibLeafDiagnostic.json` records a further complete run, which
instruments every explicit `CheckerOps.inferType`, `whnf` and
`ensureSort` call in the real declaration check. Each reference result
is compared with a positive finite producer at that exact environment
and depth. This uses the reference run to collect candidate data; it is
not a certificate field or a proof of a complete certificate.

Before adding the applied value alias and stored-definition normalization,
the producers cover 3,132/3,183 inference calls, 715/744 normalization
calls and 2,162/2,162 sort checks. All 51 inference misses are in the two
parser blocks. The 29 normalization misses are in eight blocks:

| Block | Missing normalizations | Required finite step |
| --- | ---: | --- |
| `Lean.Syntax` | 1 | `SyntaxNodeKind` to `Name` |
| `Lean.Compiler.LCNF.Alt` and mutual mates | 10 | authenticated `autoParam` unfolding |
| `ProofWidgets.Html` | 1 | `LazyEncodable Json`, through the stored definition chain |
| `Lean.Meta.Grind.Arith.Cutsat.EqCnstr` and mutual mates | 13 | ordinary nullary aliases, including `Var` and `RingExpr` |
| `Mathlib.Tactic.Translate.ArgReorder` | 1 | `Permutation` to its List/Subtype value |
| `Lean.Widget.MsgEmbed` | 1 | `CodeWithInfos` to `TaggedText SubexprInfo` |
| `Lean.Elab.Tactic.RCases.RCasesPatt` | 1 | `Syntax.Term` to `TSyntax …` |
| `Lake.BuildTrace` | 1 | `MTime` to `IO.FS.SystemTime` |

These are ordinary field types, not definition heads exposing a member's
nested container. `RootSites` remains a pre-normalization check. The new
`NestedValueAliasComparison` producer closes the parser inference pilot
(37/37 calls). A single unfolding still leaves `LazyEncodable` at another
definition head; `NestedDefinitionChain` supplies a positive finite chain
with an explicit bound below the actual whnf loop fuel. The updated
all-block operation audit is recorded below.

`MathlibLeafChainDiagnostic.json` reruns all 42 blocks with
`termTypeExtendedV` and the bounded definition-chain producer. Every
explicit operation now has a positive certificate: **3,183/3,183**
inferences, **744/744** normalizations and **2,162/2,162** sort checks.
This is at the real named environments and exact operation depths.
It does not yet measure the numeric circuit views or the final raw
certificate. The source-view transport and staged raw rigidity still
have to be assembled before the trusted nested rule can change.

`MathlibRowDiagnostic.json` runs `NestedRowCertificate.rowCertB` over
each selected row against its public walked datum. All **445/445** rows
in the 42 blocks pass the constructor, erased telescope, kinds and
recursive leaf/key readings. All **439/439** public constructors have a
selected own row. The producer's soundness theorem gives `RowRef` and
`RowMatchLiteral` from these finite checks. The reference pass and class
selection supply candidate data in this diagnostic; the finite walk
certificate and its row provenance are still part of the final rule.

## Generated-versus-stream comparison

`LambdaRuleMeasure.txt` measures the lambda comparison against the walked
public generator in its ruleless generated-recursors environment: 439/439
rules pass. An earlier unrecorded report of 586 rules was a counting error.
Only LCNF has differing binder domains (230 differences across 22 rules).

`StreamComparisonMeasure.txt` is the separately corrected stream-stage
run over all 42 blocks. It uses `consBlockRecsT p 0 out envC`, containing
generated recursors **with rules**, as `checkBlockTail` does. Of 178
recursor types, 172 are equal and skipped; all six unequal LCNF types pass
the finite `convB` at the constructor environment and the positive
separately opened domain/residue comparisons at the stream environment.
Of 439 rules, 417 are equal and skipped; the remaining 22 LCNF rules have
positive typing on both sides, positive comparison of inferred types,
and positive comparison of the whole right-hand sides. Equality skips
are not counted as tested conversions. The initial stream experiment
used the ruleless environment; it was rerun in the correct environment
before recording these claims.

`NestedStreamComparison.streamCmp_sound` proves the concrete comparison
sound at both eagernesses. `NestedConvertedRecTypes`,
`NestedConvertedStream` and `NestedConvertedGenRec` use the computed
generated types and rules, separately from the stream's records. These
are proof-side stage interfaces and component measurements; promotion
of the relaxed raw certificate and the final all-42 certificate census
are still required.

## Kernel parity at occurrence discovery

The policy is to recognise a nested container literally at its occurrence
in a constructor of the block being declared. Beta, zeta and delta must
not expose that container. Beta/zeta steps inside specialised copied
container constructors, and in typing, are separate permitted uses.

`KernelHeadControls.lean` calls Lean's kernel admission directly. A field
`List T` is accepted with one nested family. The otherwise identical
fields `(fun X => List X) T`, `let X := T; List X`, and a named
definition `Container T` are all rejected for an invalid recursive
occurrence. `Proof/Families/NestedDiscoveryControls.lean` proves that the
literal-discovery gate rejects each hidden form at every site fuel, while
accepting the literal form in its toy context. These are component
theorems; no complete toy history is claimed.

The `sites` diagnostic checks the declared constructors' opened field
types before any head reduction: a field containing a member occurrence
must be a literal family/free-variable spine, or a Pi with a member-free
domain and a recursively literal residue. All **42/42** blocks and
**519/519** declared fields pass (member-free fields pass trivially).
`MathlibSiteDiagnostic.json` records that first run. The same restriction
is now in `Spec/Rules/Families/NestedPublicSites.lean:literalSite` and
`RootSites`, required by `PublicCertificate.rootSites`. The subsequent
extended-typing run also evaluates this exact Spec function. Container
recognition at the site uses a positive family lookup; a definition head
cannot pass. No Mathlib loss requires a more permissive discovery policy.

This adds a finite expression/list walk, a member-occurrence test and a
family-kind lookup to the root walk's table group. It reuses the already
needed constructor crest, syntactic telescope opening and occurrence
operations. It does not require general normalization or a new
conversion judgment.

## Raw scalar interfaces under integration

The draft modules `NestedPublicNormalization`, `NestedPublicComparison`
and `NestedPublicInference` now state the relaxed leaves over positional
slot names. They are not yet used by `Admits` or `Covered`.

`RigidTerm` reads `isInd` and a positive `constType` fact at its exact
stage. It does not infer a new former's kind from its type-only view
entry. `HeadReduction` records beta and let steps. `DefinitionPath`
records stored-body specializations and has an explicit limit of 4096
unfoldings; the proof establishes that 4097 iterations fit con-leche's
loop fuel. The walk being integrated permits definition paths only for
ordinary leaves. Recursive leaves use head beta/let steps only, and
declared occurrence discovery additionally retains `RootSites`.

`ScalarCompare` contains positive level/Pi shape, identity-wrapper,
closed monomorphic value-alias and shared-head-reduct cases. A shared
reduct needs the positive end-in-sort head probe before reduction.
`CompareDerivation` opens Pi telescopes using the second domain's local
on both sides, with an explicit bound of 4096. Target scalar and Pi
comparison success is proved from source lookup agreements, specialized
stored bodies and the stage-derived rigid leaves, at both eager flags.

`InferAt` and `SpineAt` use these comparisons consistently. Literal
leaves read authenticated Nat/String slots and their support facts;
they do not look up native basis names in the numeric view. The natural
literal leaf includes the circuit's existing `natBounded` condition.

The new `ReservedAutoParam` helper is also preparatory. It checks the
exact one-universe identity type and body, with a prior nested member
declared `Lean.Syntax` and its nullary `missing` constructor. Rust already
pins `autoParam` and recognizes its two-argument annotation. The Lean
helper deliberately accepts more Syntax structures than that pin; the
body ignores that structure, and the proof uses only the stored
inhabitant. The scoped-name suffix needed by con-leche is proved from
the two nested-owned slots. The fail-closed reference-export link is now
in `verify.py` and has passed on the existing exports, including a
negative test with a corrupted identity body. Activation and the
ordinary-arm annotation witness remain required before the milestone
can be reported complete.

## Protected names at activation

The replacement nested arm will require every constant of the public
block to have an unprotected declared name:
`∀ v ∈ p.constants, v.name ∉ Reserved.protectedNames`. This premise
belongs to `Admits.nested` itself, with its roles and annotation function
fixed from the preceding history. It replaces the old protected-family
exception in that arm; ordinary family admission retains its own
authenticated reserved records. Rust's corresponding name/address gate
is `crates/vlean-circuit/src/store.rs:507–527`: a reserved declared name
must have the pinned address, and cannot be private.

Without the guard, a literal `Nat` original with a surplus auxiliary
class `UserList Nat` can satisfy the relaxed readings by supplying the
generator's two-motive recursors. The publication would then mark native
Nat roles, but nested-owned names are scoped and the target name would
not be native `Nat`. The private discovery certificate excludes this
presentation, so the existing live theorem is unaffected. The new guard
closes the gap before the replacement can be activated.

`NestedProtectedNameGate.py` evaluates the exact Spec protected-name
list and reads every former, constructor and recursor name from the 42
unchanged export headers. `MathlibProtectedNameGate.json` records
**42/42** passing, with no protected constants. The presentation control
`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`, `Nat.rec_1` is an expected
rejection and fails on the first three names. This is a measurement of
the added name guard, not a final certificate or a satisfiability proof
for the control. The check is a finite list lookup in the existing
name/slot table group, with no new judgment or child table.

## Surplus auxiliary presentations

The relaxed certificate does not require each outside class to be
reachable from a root-constructor occurrence. Each declared outside
class is positively certified by its seed, and selected rows and
generated recursors must still agree. Thus its auxiliary set is not
certified to be the exact set produced by Lean's syntactic discovery.
The smallest presentation illustrating the distinction is a fresh
unprotected type `T` with `mk : T`, a prior `UserList`, and a surplus
`UserList T` class with generator-produced recursors. This is a
presentation divergence: it publishes auxiliary recursors the kernel's
discovery would not generate. The block-check soundness proof covers
every admitted presentation; this does not assert that a full concrete
certificate for the example has been constructed.

Excluding surplus classes would need a provenance or reachability
predicate connecting the independently certified seeds to the root walk,
and a transport proof. That condition does not follow from the current
walk and selection components. Under the coordinator's instruction it
is recorded here instead of delaying the soundness milestone. The
protected-name guard above separately prevents surplus presentations
from creating native roles under scoped names.

## Containers hidden behind β, `let` and definitions

A container whose constructor field hides its payload behind a β-redex, a `let` or a stored definition
(`C α` with `mk : (fun X => List X) α → C α`, `let X := α; List X`, or `Wrap α` with `Wrap α := List α`),
and a type `T` with `mk : C T → T`, were built as raw kernel declarations (no frontend
normalization; `KernelParityPilot.lean`, phase `kernel`). Each container is accepted by the Lean
kernel. The plain `List α` control is accepted for `T`, but **the kernel rejects `T` in all three hidden
forms** ("arg #1 of '_nested.C_1.mk' contains a non valid occurrence of the datatypes being
declared"): its nested-occurrence discovery is syntactic, and its positivity check then meets
`List T` as a non-block inductive application. Con-leche's positivity walk normalizes each field
with `ops.whnf`, so it exposes the container: `checkBlockPass` accepts all three, and `checkDecl` accepts
each block with con-leche's own generated recursor records (`consBlockRecsT`'s). The divergence is on the
accepting side and the field types are definitionally `List T`; whether the acceptance is
semantically sound is not argued here. The same exposure is reported by the audited `whnf` (phase
`kernel`): one pair per variant, `(fun X => List X) x0 ⇒ List x0`, `let X := x0; List X ⇒ List x0`,
`Wrap x0 ⇒ List x0`.

## All 42 blocks: which `whnf` calls change

`KernelParityAudit42.ndjson` (`RunKernelParityAudit42.py`, phase `audit42`) runs the actual
`checkDecl` of each of the 42 unchanged exports with an audited `whnf` and records every call whose
normal form differs from its input, classified by the input head and the normal-form head, and whether
either mentions a block member constant or a hole variable (`nP ≤ i < nP + members`). The count
over-approximates the walk: it includes every `ops.whnf` call of the whole check (the walk's field
normalization, `Positivity.lean:915`, is one of them). All 42 blocks are accepted; 744 calls, 31 change:

* **2 β to a hole**: `Lean.Json` `(fun _ : String => x0) x3 ⇒ x0` and `Lean.PrefixTreeNode`
  `(fun _ : x0 => x3) x6 ⇒ x3`. Input and normal form mention the hole; this is the `hole` rule's head
  reduction.
* **29 unfoldings of a stored definition** (input head a definition constant), none mentioning a block
  member or a hole: 28 to a family application (aliases and wrappers such as
  `Lean.SyntaxNodeKind ⇒ Lean.Name`, `Int.Internal.Linear.Var ⇒ Nat`, `Lake.MTime ⇒ IO.FS.SystemTime`,
  `autoParam … ⇒ Eq …`, and the container-hiding `Lean.Widget.CodeWithInfos ⇒ TaggedText SubexprInfo`,
  `Lean.Syntax.Term ⇒ TSyntax […]`, `Mathlib.Tactic.Translate.Permutation ⇒ List (Subtype …)`;
  `LCNF.Alt` 10, `Cutsat.EqCnstr` 13, one each in `Syntax`, `MsgEmbed`, `RCasesPatt`, `ArgReorder`,
  `BuildTrace`) and 1 to a `∀` (`ProofWidgets.Html`: `LazyEncodable Json ⇒ Π _ : RpcObjectStore, Id (Prod Json
  RpcObjectStore)`). All are ordinary fields without a recursive occurrence.
* **No β or `let` reduction exposes a container or a `∀`** (zero `lambda`/`let` ⇒ family or `∀` pairs in
  the 42), and no unfolding yields a container or a `∀` that mentions the block.

So over the 42, requiring the literal pre-head for `cont` (the field's own head is the container) and a
syntactic `∀` for `pi`, with β/ζ for `hole`/`frameHole` and the definition chain only for ordinary
leaves, discards none of the 42. Frame holes of nested classes lie beyond the hole range tested, so
the evidence for an unfolding inside a frame is the absence of member and container mentions in the
example inputs, not a range test.

This restriction is now explicit at `NestedPublicPositiveWalk.WalkAt.cont.literal`
(`e.getAppFn = .const c us`) and `.pi.literal` (`e = .forallE a b`),
including copied frame fields. The two hole rules retain head beta/let
normalization. `NestedPositiveWalkControls.walk_visible` proves that a
field classified as nested has a syntactic Pi or a literal container
head with a positive `nestContainer` reading. Its `beta_no_nested`,
`zeta_no_nested` and `definition_no_nested` theorems reject the three
hidden-container field shapes at every walk fuel. They are component
rejections; the final certificate census must retain the corresponding
controls as expected rejections. These are syntax/lookup clauses in the
existing expression and walk table group, with no additional child table
or conversion judgment.

## Numeric leaf census

`NumericProducerAll42.txt` measures the exact numeric producers
`inferAtTypeG`, `normAt`, `compareAtB` and `streamCompareAtB`. It uses one
global slot per constant, positional universe formals, stage-derived
inductive flags, and computed generated types for the recursors in the
rule view. All 42 blocks ran serially in 514 seconds. The measured leaves
pass: 57/57 former types as sorts, 260/260 constructor types, 519/519
declared field normalizations, 178/178 stream recursor types as sorts and
439/439 stream rule right-hand sides inferred. The six unequal LCNF
recursor types compare positively; its 22 unequal rules have positively
compared types and 22/22 right-hand sides accepted by the exact public
stream producer.

Plain `compareAtB` has no lambda branch, so it rejects those 22 right-hand
sides; that informational rejection is expected. `RuleAgreeAt` uses
`StreamCompareAt`, whose lambda telescope requires identical opened
terminal bodies with an `InferAt` derivation, and it accepts all 22.

This remains a leaf measurement. The harness does not establish
`HeadSupport`, literal basis entries, correspondence of the stage's
`isInd` column to an admitted history, or `Source.valid`. Its generated
family is still extracted from `checkBlockRec`, rather than the public
certificate's own generator. The raw walk, row selection and all other
certificate fields must be validated together before this can be called
the final certificate census. No `Admits` or `Covered` activation follows
from this artifact alone.

## Source, basis and stage validation (conditional on the admission history)

The partial census in this section predates the reserved-record merge. The
complete factory census below supersedes its authentication and string-basis
failures; its distinction between publication facts and prefix term typing
still applies.

`Proof/Families/NestedPublicSourceCertificate.lean` decides `SourceEntry.valid`
and the `Sources` structure (`sourcesB`, `sourcesOf`) from a finite list of
facts of the preceding context, and builds `NatEntry` and `StringEntry`
(`natEntryB`, `stringEntryB`). `HeadSupport` at the six fixed bundles is a
theorem from `Sources` alone (`headSupport_beforeBundle` through
`headSupport_streamBundle`): a view entry is either a stored source entry,
whose validity gives a type fact, or a block constant that the stage types.

`Proof/Families/NestedPublicContextFold.lean` derives those facts from the
history. `foldFacts decls` lists what `publishPoint`, `publishQuotient`,
`Families.published` and `PublicBlock.published` publish, with the roles
`Reserved.roles (canonical prior)`, and `admits_inv` shows every context
reached by `Admits decls Γ` satisfies them. `sourcesOfAdmits`,
`natEntry_of_admits` and `stringEntry_of_admits` are unconditional given that
history; no fact is read from a name. The one remaining premise is the
history itself: its term-typing steps (the checks of each prefix declaration)
and the `authentic` premises of protected names are not validated by the
numeric run. `NumericFoldAll42.txt` evaluates the authentic premises
finitely (`pointMatches`, `blockMatches`, the `autoParamMatches` helper) and
lists the protected declarations that fail them; for those the history
cannot be admitted as the Spec stands, so they are unhandled cases, not
facts. A string-literal basis exists only where `String` itself matches its
reserved identity, which needs its external dependencies authenticated.

The type and value providers are arbitrary in the Spec (`publish`,
`withTypes` and the `ctorData` rows leave them unconstrained), so the `0` in
`Fact.type … 0` is a canonical witness, not a premise. `admits_typeExact`
shows the published type relation is exactly the `type` facts of `foldFacts`;
with `blockFreeB` this gives the `constType` half of a public block's
freshness over a history (`blockFresh_of_admits`). `slotPrivate = false` at
the block's slots is not determined by the public history, because the hidden
slots of prior nested steps live in their certificates; it stays the explicit
premise `hpriv`. A constructor-data lookup is positive only
(`ctorData_of_admits`). Over the constructed context `Fact.context F` both
are exact and finite (`blockFresh_context`, `ctorData_context`).

`NumericFoldAll42.txt` reruns the leaf, walk and row gates on the folded view
with the literal basis taken only from validated `natEntryB`/`stringEntryB`.
All 42 blocks pass except where a string literal occurs: `String` is never
authentic under the current `Reserved` (its identity names `ByteArray` and
`UInt32`, which have no records), so `StringEntry` is absent and a literal
string cannot be typed. This costs `Lean.Parser.Tactic.MRefinePat` and
`MCasesPat` 7 constructor types, 4 stream recursor types and 15 stream rule
right-hand sides (253/260, 174/178, 424/439 overall); the former types
(57/57), field normalizations (519/519), generated-versus-stream comparisons
and all 445 recorded rows still pass. The name-based pilot reached 260/260
only by pinning `String` by name.

The earlier name-derived pilot (`NumericSourceAll42.txt`) assumed the facts as
`Holds before F`; the fold replaces it, and its facts used the slot as provider.

## Numeric apartness and recorded-row census

The raw `keyApartAtB` producer validates all 51 apart class-row pairs
(`NumericApartAll42.txt`), alongside 445 literal matches, with no missing
pair among 496. Its universe-apart branch requires `isEquivList = some
false`; no measured pair uses that branch. These are positive
`KeyApartAt` derivations. Failure of the literal-match producer is never
used as an apartness premise.

`NumericRowAll42.txt` runs the raw `rowSelectB` producer on all 445
recorded rows. Every row passes `RowSelectAt`; all 496 relevant class-row
pairs pass its match-or-apart clause, and all 445 matching public
constructors pass the row relation against their walked datum `x.tyN`.
The literal-match decision has a proved equivalence with the Spec's
`KeyMatch`, so the producer checks every class which matches. The 445
matches equal the checker's selected-row count; this comparison is by
count, not yet by row identity.

The row harness computes the generated family with the public
`pubGenWithData`, using proposed classes, class readings and walked data
obtained from the checker's pass. It still assumes the source, stage,
`HeadSupport` and literal-basis facts listed above. The finite walk,
root and seed producers now have soundness proofs, but their success on
these blocks and their exact outputs remain separate validation work.
Neither census establishes a complete `RelaxedCertificate`.
## Numeric walk, root and seeds

`NumericWalkAll42.txt` measures the exact finite `rootCertB` and `seedB`
producers. All 42 roots and 121 seeds succeed. They return 1171 rows,
with 439 distinct rows; the checker's tables also contain 439 distinct
rows. In every block the distinct rows are syntactically equal, in the
same order, including free-variable annotations. There is no missing or
extra row. The additional repetitions come from the producer's lack of
a frame cache.

The row-selection producer accepts the returned distinct rows in every
block. Their selected class rows reconstruct the public generator:
`pubGenWithData` succeeds, and its constructor data (`tyN`, `tyD` and
kinds included) agrees with the renamed checker proposal on all 42.
The producer uses gas 2000, telescope index 100000, the least member
crest bound for the common member index, and each seed's own walk bound.
Every block finishes in at most 68 seconds.

The shape, parameters, class majors and class reading remain proposals
from the checker. The rows, holes and walked generator data are computed
by the new producers. The source and literal-basis validation is still
separate; these results alone are not complete certificates.

## Numeric stream, projection and iota components

`NumericTailAll42.txt` runs the exact `recTypeAtB`, `ruleAgreeAtB`,
`projectionAtB` and `rulePartsAtB` producers over all 42 blocks, serially
in 479.67 seconds. All pass: 6/6 unequal recursor types and 22/22 unequal
rules (all LCNF), 20/20 projection tables and 439/439 iota readings.
Equal stream types and rule bodies take the certificate's equality arm
and are not counted as conversion tests.

The recursors use the Spec's universe list: the motive name followed by
the block formals when large. Recorded firing levels and parameters are
renamed with the recursor type and rule body. The initial LCNF pilot
omitted that firing-data renaming and rejected three auxiliary iota
readings; correcting the harness gives 22/22.

This component harness still uses metadata proposals for its context,
literal slots and annotation roles, and obtains generated terms from
`checkBlockRec`. It neither proves that the names authenticate those
roles nor constructs a complete certificate. The final gate must use
validated source entries, optional literal support, fixed bundles and
the public generator together.


## Unwired point authentication preparation

`Spec/TermAdmission/ReservedPointMatches.lean` defines
`pointMatchesWithAutoParam`: an ordinary record match or the standalone
`autoParamMatches` helper applied to prior nested public blocks. It does
not change `Reserved.lean`, `canonical`, `Admits` or `Covered`. The proof
side gives the exact two-way case split and equality with the old
matcher for every non-`autoParam` point. Activation must pass exactly the
nested declarations preceding the point, update annotation identities
for ordinary families, and activate alongside proved nested admission.

## Full factory pilots at the constructed context

`NumericFullPilot.lean` decodes the target public block and runs `factsCheck`.
The factory computes the complete witness, including classes, walked data,
generated types and rules, and returns a full `RelaxedCertificate` at
`Fact.context F`. Its soundness derives the source, stage, literal support,
freshness and constructor-data premises at that context. The harness selects
literal slots only when their entry validators succeed. It authenticates
annotation identities with the preview dispatcher, including the prior
`Lean.Syntax.missing` witness for `autoParam`.

`NumericFullConstructedPilots.txt` records successful full certificates for
Json, LCNF.Alt and Cutsat.EqCnstr. The single-pass Cutsat factory took 171848 ms.
The earlier diagnostic path evaluated the gate repeatedly and hit its
14-minute bound; an isolated run passed all 43 field checks. Sharing fixed
block readings in the literal-site and generated-rule gates preserves their
soundness proofs and avoids rebuilding those readings for every field or rule.

The facts in these three pilots still come from names and metadata. They are
consistent constructed contexts, but this does not authenticate the real
preceding history. These pilots are not the final 42-block gate. The final
factory run must use the publication fold's facts and report prerequisite
authentication separately. In particular, the publication-fold census found
seven constructor types with string literals that the earlier name-derived
basis had hidden. The publication-fold factory census below confirms that the
merged reserved records close that gap.

## Full factory over publication-fold facts: all 42 Mathlib blocks (pre-activation)

This section is the historical pre-activation run, kept with its timings; the activated census is below.

`NumericFullFoldAll42.txt` records the full `factsCheck` factory at
`Fact.context (foldFacts decodedPrerequisites)`, using the memoized fold
proved equal to `foldFacts`. All 42 blocks produce a complete
`RelaxedCertificate`. The builder computes the witness, including the root
and seed rows, selected class data, public generator, generated types and
rules, projection tables and iota readings. No checker-generated witness is
supplied to the factory.

Every protected prerequisite record authenticates; a failed authentication
is a hard error. Every target's constants carry unprotected names (42/42).
The optional literal slots come only from the finite entry validators.
`autoParam` authentication uses the preview helper over exactly the nested
declarations preceding the point. Its activation remains separate.

The serial census ran in two bounded invocations. Successful block times
total 1287.18 seconds; the slowest are Cutsat.EqCnstr (174.44 seconds),
TacticParsedSnapshot (150.48), MsgEmbed (110.04), InfoTree (103.52),
StepTree (100.78) and SnapshotTree (99.16). MsgEmbed exhausted the first
invocation's remaining 47 seconds and passed on its fresh budget. The raw
artifact retains that timeout and the successful retry.

This establishes factory acceptance on publication-derived facts, with
protected identities checked. It does not validate the term-typing steps
of every prerequisite or prove `Admits` for the decoded Mathlib prefixes.
The small Rose and toy Syntax certificates separately have kernel-checked
proofs over the actual admitted UserList prefix; at the time of this run the model chain helpers
still took the complete history as a parameter. Historical: the closed witness histories are now built from the
empty history (0f1b2039); the main model theorems and the Rose, mutual and through-Box model witnesses compile, and
the optional `autoParam` case is still pending.

## Repository nested exports through the full factory

`ExportFullFoldPilot.lean` reads a lean4export file with con-leche's parser, folds its declarations into the
context facts (`foldFactsTab`), authenticates every protected record, and runs the full certificate factory on
each nested declaration against the history before it. Recursor records are put in public order first (the
export lists `T.rec_1` before `T.rec`). `RepositoryNestedFullFold.txt` records the run: all 20 nested
blocks of `NestedAdmission.ndjson`, all 10 nested blocks of the five related exports and the `Lean.Syntax`
block of `KernelNames.ndjson` produce a full certificate: 31 occurrences. Prefix `Admits` and term typing stay pending.

The two cases the root walk first rejected are repaired in the public rule. `LetRose` (`children : let T := List LetRose; T`)
is read through a root field that is the identity `let` over a literal container (`act = []`, `letE _ v (bvar 0)`
with a literal container `v`); a `let` anywhere else, or one that is not the identity, stays rejected.
`NestedAxiom` (`Prod Element NestedAxiom` with `axiom Element`) is read through an inert axiom or opaque head
(`Inert.constant`: stored kind axiom or opaque, primitive class 0, no eliminator, typed). Its soundness takes the
stored `axiomInfo` from the history model (`PointKinds`, preserved by every point installer), which makes the head
stuck, and a name that is no `Nat` operation; the whnf guards are the same as for a family head. The Spec adds no
`autoParam` exclusion: an authenticated `autoParam` point is definition-kind and cannot enter `Inert.constant`.

Controls: the protected-name presentation `Nat` with a surplus auxiliary class is rejected (guard and
builder); a container `C` hiding `List` behind a β-redex, a `let` or a stored definition, with `T` nested
through `C T`, is rejected at the root walk in all three forms, as the kernel does, and the plain form is
accepted; the `axiomElem` and `familyElem` controls are both accepted, as the kernel does.
The `natSurplus` rejection is the guard and builder only; it makes no claim that a full surplus presentation is
satisfiable or that the kernel produces such an auxiliary.

### The activated census over all 42 Mathlib nested blocks

`RunNumericFullFoldAll42.py` ran `NumericFullFoldPilot.lean` serially over the 42 inventoried blocks, at the
activated dispatcher (`pointMatchesWithAutoParam` over exactly the prior nested blocks) and the repaired factory.
`NumericActivatedFullFoldAll42.txt` records it under `HARNESS SHA256 153f3721…` (local source closure of the pilot,
the manifest, toolchain and mathlib revision). All 42 produce the full certificate at `Fact.context (foldFacts)`;
every protected point, protected family and `autoParam` helper authenticates, with no failed authentication.
One block was cut by the invocation budget and rerun from scratch; its timeout record stays in the file. Prefix
`Admits` and term typing are not validated by this run.
