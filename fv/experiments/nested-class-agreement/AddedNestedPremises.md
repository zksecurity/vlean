# Added nested checks and circuit work

The raw `Certificate` and `Admits.nested` remain the inspected circuit
mirror. `StrengthenedAdmits` adds the checks below. Nested steps remain
outside `Covered`; none of the proposed checks below is a substitute for
the unfinished proof that the pure public installer succeeds.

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

| Candidate and current Lean location | Circuit work | Evidence and exclusions | Purpose and status |
| --- | --- | --- | --- |
| `Proof/Families/NestedLiteralCertificates.lean:Typing` | Positive typing tree with exact argument domains, plain `LInst`, `Inst`, `Abs` and constant-type lookups. Reuses all constituent judgments; the literal typing tree needs its own rule variants or a new judgment. | `CensusLiteralInference.lean` at budget 2048: 28/31 repository occurrences and `Lean.Syntax` pass on every public type and RHS. `SiteRose`, `LetRose` and `SpecialRose` fail. This checks inference alone, not agreement with a generated expected type. | Actual pure inference is proved from the tree. The per-stage contexts and eventual added gate are not yet wired. |
| `Proof/Families/NestedLiteralFormers.lean` and `NestedLiteralCtors.lean` | Shared parameter opening, constructor result-head/parameter comparisons, literal field/index typing, and positive level bounds/equivalence. These use instantiation, abstraction, list walks and existing positive level judgments. | No full census of the assembled stage certificates yet. Rose's public constant types have literal typing at their actual stages. | Actual former, constructor and index-sort stage equations are proved. These predicates are not trusted premises yet. |
| `Proof/Families/NestedLiteralWhnf.lean:LiteralWhnf` and `NestedLiteralKeys.lean:SpineTyped` | Syntax heads must be inert; resolve the head as an inductive, constructor or axiom, avoiding Nat operation names. Type each key argument literally against its instantiated domain; use positive level equivalence at outside result sorts. | No complete census of this assembled condition yet. | Proves identity whnf, family key checks and instantiated container readings. Needed for a finite public positivity certificate, not for more exact grouping. |
| `Proof/Families/NestedPublicGenerator.lean:pubGen` and `PubGenCert` | Compute public classes, constructor specialisations, motives/minors, prefix and eliminator rules from finite syntax. Compare published types and RHSs to those generated terms. Add public walk/generation certificate rules; use existing substitution, abstraction, typing and syntactic equality as leaves. | Prototype controls: NumericRose and the two-key constant-domain PositiveControl pass. `Layers` and `DoubleShell` are accepted by con-leche but fail uniform/self-or-refl checks. Other negative controls fail at least one check. The full 31-occurrence and `Lean.Syntax` census is pending. | Avoids requiring a general shadow-to-public-generator completeness theorem. Its pure generator run must still be proved from the certificate. Canonical-name lowering, equivariance and public table provenance remain open. |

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
