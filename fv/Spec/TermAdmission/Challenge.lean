/-
The nested arm states the planned replacement of circuit admission. Rust at
the pinned revision still implements the kernel-style private pipeline. Pins
on those sources trigger re-inspection of proof-side audit material, not a
mirror check for this replacement. The nested part of the theorem says
nothing about the circuit until the replacement is implemented.

Soundness gives a model of con-leche's constantsOf for a covered admitted
history. The translation preserves declared names and uses positional universe
names. Each published theorem is a constant whose type has an inhabitant.

This claim does not interpret individual Check, Infer, DefEq or Red
derivations on open terms. It makes no claim about rules that require
declarations outside Covered.

The standard axiom predicate checks exact types and canonical prerequisites
for propext, Classical.choice and Quot.sound. Nonstandard axiom choices range
over models of the preceding declarations agreeing with earlier choices.
Each choice must allow the later choices. This ranges over more models than
just least fixed points. With only standard axioms there is no axiom choice
premise. The consistency corollaries exclude ∀ p : Prop, p as the type
of a translated constant and exclude False when the history declares
its canonical eliminator. They do not address arbitrary checked terms.

The model reads declarations as con-leche does. sorryAx is not protected.
An axiom with that name still requires a choice even though its record is
omitted. A definition whose value mentions any constant with that name is
read only at its type, as are theorems and opaque declarations.

Coverage includes ordinary points, the five supported protected definitions
optParam, outParam, semiOutParam, eagerReduce and autoParam, and canonical Quot.sound.
It includes authenticated
Eq, Bool, Nat and List, the four quotient steps, and families without protected entries,
including the indexed, empty, direct, direct recursive and general recursive
single-member cases and mutual blocks. Mutual admission is witnessed in
FamilySoundness.mutualCertificateWitness. The nested arm uses the positive public
certificate in NestedPublicRelaxedCertificate.lean and requires unprotected
declared names. It is included in Covered under the planned replacement rule. The private compile/check/restore audit is outside Spec. For a general recursive family the model
gives sets at the indices, closed under constructors. Recursor equations
are read by con-leche through Eq; without a canonical Eq declaration the
conclusion does not pin the interpretation of that name. It does not assert
least fixed points.
Canonical Nat supplies the Nat and constructor addresses and class 15 on
Nat.succ. The check-nat and infer-nat rules, red-nat-zero, red-nat-succ,
red-nat-succ-lit and red-iota-succ can fire in covered histories.
Class 15 enables stuck-succ and the unary natural safety checks, and
ordinary red-iota then requires a literal major for Nat.succ.
The six structural arithmetic definitions (Nat.add, Nat.sub, Nat.mul,
Nat.pow, Nat.beq and Nat.ble) and Nat.shiftLeft are covered, including
their literal result rows and primitive delta fallbacks. The other seven
certificate-backed Nat definitions and the protected String and Char
declarations are outside this statement. The separate arithmetic and
string certificate challenges cover those cases under their explicit
acceptance hypotheses and witness their admitted operations. All three
coverage predicates include authenticated autoParam and public nested blocks.
Core rule soundness is proof-internal.

familyWitness reaches a block from empty and reads both equations.
familyEliminationWitness checks a use of the second equation of an admitted
enumeration. familyAxiomWitness exhibits a satisfiable axiom of a family
type. The reserved Eq and Bool witnesses authenticate their family names.
Their elimination witnesses admit definitions or
theorems using their canonical recursors and check the reductions.
reservedEqKWitness uses the K reduction with an axiom as the major premise.
reservedBoolBothArmsWitness exhibits both certificates for the same block.
quotientWitness admits Eq, all four quotient members and a definition checked
using Quot.ind, then exhibits its reduction and a model of the history.
quotientLiftHistoryWitness checks the representative and exhibits Quot.lift
reduction at universe zero in an admitted history.
reservedNatWitness admits canonical Nat and reads its three address roles.
reservedNatAddWitness admits the exact Nat.add export with all its
dependencies, a reduction from 1 + 1 to 2, and a public model.
The proof uses the literal addition row.
The row reads the pinned address, the monomorphic type and the two literal
operands (vlean-circuit/src/rule/natural.rs:145–188 and complete_nat_sum).
reservedNatLiteralWitness builds
on that block, checking and reducing Nat.rec on the literal 2 and
exercising both directions of literal/constructor conversion.
nonLiteralSuccessorIotaWitness exercises the successor row on a constructor
application. naturalAxiomWitness chooses an inhabitant of Nat in every
interpretation of the preceding family.
userRecursiveEliminationWitness admits an unprotected recursive family.
Its successor equation computes both a definition's declared type and its value.
mixedDirectRecursiveWitness admits a block with both a recursive constructor
and a constructor with an independent field.
reservedListWitness reads the two protected List constructor roles in a
covered history and exhibits a model of its declarations.
userListEliminationWitness computes a declared type through a polymorphic
list's recursive call. functionFieldEliminationWitness uses a call under
a lambda in a type conversion. userRecursiveIndexedWitness eliminates a
recursive indexed Prop family over a user-defined Peano type.
recursivePropLargeEliminationWitness exercises large elimination from a
recursive Prop family. binaryTreeEliminationWitness needs both recursive
calls to check the definition.
propFamilyWitness exercises a covered Prop family with fields but without
large elimination. indexedFamilyWitness exercises a covered indexed family.
mutualFamilyWitness gives a public model of a covered two-member block.

dependentAxiomsWitness chooses P to realize a later axiom of
type P. universalAxiomCounterexample rules out a choice at ∀ p : Prop, p.
standardAxiomsWitness admits canonical Quot.sound without asking for a value.
allStandardAxiomsWitness admits all three standard axioms in one history,
with their prerequisites and all four quotient entries.
falseDeclarationWitness supplies a history for noFalseType. It reaches
canonical False, then admits a theorem and a definition whose records both
appear in the translated history.
publicIotaWitness shows that in every public model of a history with
canonical Eq and a user enumeration, the constructors have distinct
values and the recursor at each computes its data-valued minor.
protectedPointWitness admits each supported protected point and a use of it.

Admission premise not yet implemented in Rust on main    Rule
Read canonical Quot.mk                            QuotientStep for Quot.lift
Authenticate the full standard Quot.sound axiom   Admits.point through Reserved.pointMatches
Check the stripped annotation is a type           Opens.pi.typed, when changed
Check opened index domains are types               IndexedFormerOpening.indexDomainSorts
Separate recursive fields from later domains and indices  RecursiveConstructor.shape (RecursiveSeparation)

Draft PR #66 implements the five premises above and is not merged.
The mutual arm has the same opened-index and recursive-separation premises,
in MutualFormerOpening.indexDomainSorts and MutualConstructor.separation.
Equation closure is already enforced by the constructor's CloseLam and
RecursorRuleCheck reads (rule/family.rs:917–928,1095–1101).

The direct and empty paths are the cases in rule/inductive.rs. Its field
axiom-set checks are outside the term-level abstraction.

The term rules mirror rule.rs, rule/{family,inductive,quotient}.rs and
store.rs::slot_air in crates/vlean-circuit by inspection at
e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845, without a differential CI check.
The retired nested mirror uses rule/nested.rs and rule/nested/*.rs at
0e63d942. Those pins and shared rule sources in nested-rule-sources.json now
serve only to trigger re-inspection of the proof-side private-pipeline audit.
crates/vlean-hash/src/reserved_pins.rs supplies the protected spellings.
verify.py compares the explicit point records and family identities against
tests/lean/*.ndjson, checks Eq, Nat and Quot.sound against con-leche's kernel pins, and
runs comparator. GenerateReserved.lean renders the arithmetic address closure
from NatArithmetic.ndjson and checks shared cones in LiteralAdmission.ndjson.
The existing handwritten
identities take precedence over their copies in that generated closure.
The Rust pin test hashes the same fixtures (vlean-cli/tests/workflow.rs:1918–1934,2343–2360)
and runs in the workspace test job (.github/workflows/ci.yml:67–80).
Theorem proofs are not address fields (vlean-hash/src/lib.rs:346–349).
The recursor name is checked separately (vlean-circuit/src/rule/family.rs:638–644
and rule/inductive.rs:166–172). Bool and Eq identities are reachable by admission.
The Nat witnesses reach its structural identity through recursive admission.
List's structural identity is authenticated by the List.nil and List.cons
address pins (vlean-circuit/src/store.rs:513–526 and
vlean-hash/src/lib.rs:384–404). General recursive admission checks its
recursor and assigns the listNil and listCons roles.
Char and String require authenticated dependencies and remain outside Covered.
AutoParam is authenticated separately over exactly the preceding nested
blocks: its identity body and a nullary Lean.Syntax.missing inhabitant must
match. It is not one of the four ordinary point records.
-/
import Spec.TermAdmission.Coverage
import Spec.TermAdmission.PublicAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (ax : AxiomHypothesis V h.declarations) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

theorem soundnessStandard (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

theorem noUniversalType (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations)
    {c : ConLeche.ConstantInfo} (declared : c ∈ ConLeche.constantsOf (translate h.declarations)) :
    c.type ≠ .forallE (.sort .zero) (.bvar 0) := by sorry

/-- The prelude's False cannot be the type of a translated record. -/
theorem noFalseType (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (standard : StandardAxiomsOnly h.declarations)
    (hasFalse : ConLeche.DeclaresFalse (· ∈ ConLeche.constantsOf (translate h.declarations)))
    {c : ConLeche.ConstantInfo} (declared : c ∈ ConLeche.constantsOf (translate h.declarations)) :
    c.type ≠ .const ConLeche.falseName [] := by sorry

/-- After the empty family reaches canonical False, an ordinary theorem `False → False` proved by
the identity and the definition `Prop : Sort 1` are admitted. Their records are in the public
constants and the whole history has a model. -/
theorem falseDeclarationWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (thm dfn : Point),
      h.declarations = [.point dfn,.point thm,.family b] ∧ b.members = [m] ∧
      m.former.name = ConLeche.falseName ∧ m.former.type = .sort .zero ∧ m.ctors = [] ∧
      thm.value = .theoremDecl (.lam (.const m.former.index []) (.bvar 0)) ∧
      thm.type = .pi (.const m.former.index []) (.const m.former.index []) ∧
      dfn.value = .definition (.sort .zero) ∧ dfn.type = .sort (.succ .zero) ∧
      (∀ d ∈ h.declarations, Covered d) ∧ StandardAxiomsOnly h.declarations ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresFalse C ∧
      (∃ cv : ConLeche.ConstantVal, C (.thmInfo cv) ∧ cv.name = thm.name ∧
        cv.type = .forallE (.const ConLeche.falseName []) (.const ConLeche.falseName [])) ∧
      (∃ (cv : ConLeche.ConstantVal) (v : ConLeche.Expr) (hint : ConLeche.ReducibilityHint),
        C (.defnInfo cv v hint) ∧ cv.name = dfn.name ∧ cv.type = .sort (.succ .zero) ∧ v = .sort .zero) ∧
      (∃ model, ConLeche.IsModel V model C) := by sorry

/-- The choice for P allows a later choice at the dependent axiom h. -/
theorem dependentAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      AxiomHypothesis V run.declarations ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate run.declarations)) := by sorry

/-- A type can pass admission as an axiom while having no possible value. -/
theorem universalAxiomCounterexample (V : Type _) [ConLeche.SetTheory V] :
    let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point bad] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      ¬ AxiomHypothesis V run.declarations := by sorry

/-- A covered history can contain the canonical quotient axiom without
requiring an axiom choice. -/
theorem standardAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (run : Admitted Γ),
      (∀ d ∈ run.declarations, Covered d) ∧ StandardAxiomsOnly run.declarations ∧
      AxiomHypothesis V run.declarations ∧
      (∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate run.declarations))) ∧
      ∃ p, Declaration.point p ∈ run.declarations ∧
        p.name = ConLeche.quotSoundName ∧ p.value = .axiomDecl := by sorry

/-- Each supported protected definition can be the first admission and supply
the polymorphic body of a second declaration. The eager flag follows its name. -/
theorem protectedPointWitness (k : ConLeche.Name)
    (supported : k ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    ∃ (w : Point) (Γ : Families.Context) (h : Admitted Γ),
      let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
      h.declarations = [.point alias,.point w] ∧ w.index = 0 ∧ w.name = k ∧ w.universes = 1 ∧
      canonical h.declarations 0 = some k ∧ Γ.1.eagerReduce 0 = decide (k = ConLeche.eagerReduceName) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := by sorry

theorem quotientWitness (V : Type _) [ConLeche.SetTheory V] :
    let two : Level := .succ (.succ .zero)
    let carrier : Expr := .sort (.succ .zero)
    let relation : Expr := .app (.const 0 [two]) carrier
    let quotient : Expr := .app (.app (.const 3 [two]) carrier) relation
    let mkHead : Expr := .app (.app (.const 4 [two]) carrier) relation
    let rep : Expr := .app mkHead (.sort .zero)
    let eqOn (x y : Expr) := Expr.app (.app (.app (.const 0 [two]) quotient) x) y
    let motive : Expr := .lam quotient (eqOn (.bvar 0) (.bvar 0))
    let minor : Expr := .lam carrier (.app (.app (.const 1 [two]) quotient) (.app mkHead (.bvar 0)))
    let body : Expr := .app (.app (.app (.app (.app (.const 6 [two]) carrier) relation) motive) minor) rep
    let refl : Expr := .app (.app (.const 1 [two]) quotient) rep
    let d : Point := ⟨7,.str .anonymous "quotIndRefl",0,eqOn rep rep,.definition body⟩
    let decl (i : Nat) (k : Core.Admission.QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,3,4⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.quotient (decl 6 .ind),.quotient (decl 5 .lift),
        .quotient (decl 4 .ctor),.quotient (decl 3 .former),.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 3 = some ConLeche.quotName ∧
      canonical h.declarations 4 = some ConLeche.quotMkName ∧
      canonical h.declarations 5 = some ConLeche.quotLiftName ∧
      canonical h.declarations 6 = some ConLeche.quotIndName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      AxiomHypothesis V h.declarations ∧
      Core.Red Γ.1 Γ.2 body refl ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

theorem familyWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (l r : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧ l.index ≠ r.index ∧
      Γ.2.recItem m.recursor.index 0 l.numFields l.index l.rhs ∧
      Γ.2.recItem m.recursor.index 1 r.numFields r.index r.rhs := by sorry

theorem reservedBoolWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true := by sorry

/-- A closed recursor application is checked in a definition and selects
the opposite constructor from its major premise. -/
theorem familyEliminationWitness :
    let choice : Expr := .const 0 []
    let left : Expr := .const 1 []
    let right : Expr := .const 2 []
    let motive : Expr := .lam choice choice
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) right) left) right
    let d : Point := ⟨4,.str .anonymous "select",0,choice,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Core.Red Γ.1 Γ.2 body left ∧ ∃ q, Γ.1.constValue d.index body q := by sorry

/-- An axiom of a covered family's type is satisfiable in sequence. -/
theorem familyAxiomWitness (V : Type _) [ConLeche.SetTheory V] :
    let d : Point := ⟨4,.str .anonymous "picked",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      AxiomHypothesis V h.declarations := by sorry

/-- Indexed equality is reachable under its authenticated family identity. -/
theorem reservedEqWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 1 = some ConLeche.eqReflName ∧
      Γ.2.isInd 0 = true := by sorry

/-- A proposition with two field-bearing constructors does not support
large elimination. The family is covered and requires no axiom choice. -/
theorem propFamilyWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
        (m : Families.Member) (l r : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧
      m.former.type = .sort .zero ∧ l.numFields = 1 ∧ r.numFields = 1 ∧ b.large = false ∧
      (∀ d ∈ h.declarations, Covered d) := by sorry

/-- An indexed family is reachable and has a public model. -/
theorem indexedFamilyWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.numIndices = 1 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      AxiomHypothesis V h.declarations ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- A mutually recursive block of two families has a public model. -/
theorem mutualFamilyWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ b.members.length = 2 ∧ b.recursive = true ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- Admission authenticates recursive Nat and publishes all three address roles. -/
theorem reservedNatWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ b.recursive = true ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      Γ.1.natAddress 0 = true ∧
      Γ.1.natCtorAddress 1 = some false ∧ Γ.1.natCtorAddress 2 = some true := by sorry

/-- Quot.lift reduces on a checked representative from a proposition in an
admitted quotient package over canonical Eq. -/
theorem quotientLiftHistoryWitness :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let carrier : Expr := .app (.app (.app (.const 0 [one]) prop) point) point
    let value : Expr := .app (.app (.const 1 [one]) prop) point
    let relation : Expr := .app (.const 0 [.zero]) carrier
    let rep : Expr := .app (.app (.app (.const 4 [.zero]) carrier) relation) value
    let fn : Expr := .lam carrier point
    let related : Expr := .app (.app relation (.bvar 1)) (.bvar 0)
    let respects : Expr := .lam carrier (.lam carrier (.lam related value))
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 5 [.zero,one]) carrier)
      relation) prop) fn) respects) rep
    let decl (i : Nat) (k : QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,3,4⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations =
        [.quotient (decl 6 .ind),.quotient (decl 5 .lift),.quotient (decl 4 .ctor),
          .quotient (decl 3 .former),.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 5 = some ConLeche.quotLiftName ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Check Γ.1 Γ.2 value carrier ∧
      Core.Red Γ.1 Γ.2 body point := by sorry

/-- Eq.rec reduces on refl in an admitted theorem over canonical Eq. -/
theorem reservedEqEliminationWitness :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let eqE (α a b : Expr) := Expr.app (.app (.app (.const 0 [one]) α) a) b
    let statement := eqE prop point point
    let proof : Expr := .app (.app (.const 1 [one]) prop) point
    let motive : Expr := .lam prop (.lam (eqE prop point (.bvar 0)) statement)
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point) proof
    let d : Point := ⟨3,.str .anonymous "eqK",0,statement,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Core.Red Γ.1 Γ.2 body proof := by sorry

/-- With an axiom as major premise, canonical Eq.rec uses its K row. -/
theorem reservedEqKWitness (V : Type _) [ConLeche.SetTheory V] :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let eqE (α a b : Expr) := Expr.app (.app (.app (.const 0 [one]) α) a) b
    let statement := eqE prop point point
    let proof : Expr := .app (.app (.const 1 [one]) prop) point
    let motive : Expr := .lam prop (.lam (eqE prop point (.bvar 0)) statement)
    let major : Expr := .const 3 []
    let axiomPoint : Point := ⟨3,.str .anonymous "eqProof",0,statement,.axiomDecl⟩
    let body : Expr := .app (.app (.app (.app (.app (.app (.const 2 [.zero,one]) prop) point) motive) proof) point) major
    let d : Point := ⟨4,.str .anonymous "eqK",0,statement,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.point axiomPoint,.family b] ∧
      canonical h.declarations 0 = some ConLeche.eqName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      AxiomHypothesis V h.declarations ∧
      Γ.1.kind 3 = .axiomSlot ∧
      ∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .k body reduct ∧
      Core.Red Γ.1 Γ.2 reduct proof := by sorry

/-- Bool.rec selects its second branch when the major premise is Bool.true. -/
theorem reservedBoolEliminationWitness :
    let B : Expr := .const 0 []
    let low : Expr := .const 1 []
    let high : Expr := .const 2 []
    let motive : Expr := .lam B B
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) high) low) high
    let d : Point := ⟨4,.str .anonymous "select",0,B,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.boolName ∧
      canonical h.declarations 2 = some ConLeche.boolTrueName ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Core.Red Γ.1 Γ.2 body low := by sorry

/-- The same authenticated Bool block satisfies both the family and direct
admission certificates from empty. -/
theorem reservedBoolBothArmsWitness :
    let roles := Reserved.roles (canonical [])
    let annotations := Reserved.annotations (canonical [])
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧
      Γ = Families.published roles Core.Admission.empty b ∧
      canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true ∧
      Families.IndexedMember roles annotations (Families.withColumns Core.Admission.empty b roles) b m ∧
      Families.DirectMember roles annotations (Families.withColumns Core.Admission.empty b roles) b m ∧
      (∀ d ∈ h.declarations, Covered d) := by sorry

/-- A user-defined successor equation computes a type used by point admission. -/
theorem userRecursiveEliminationWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let major : Expr := .app S Z
    let typeOne : Expr := .sort (.succ .zero)
    let typeMotive : Expr := .lam N typeOne
    let typeMinor : Expr := .lam N (.lam typeOne N)
    let computed : Expr := .app (.app (.app (.app (.const 3 [.succ (.succ .zero)]) typeMotive) N) typeMinor) major
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) major
    let d : Point := ⟨4,.str .anonymous "pred",0,computed,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧ b.recursive = true ∧
      canonical h.declarations 0 = none ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Core.Red Γ.1 Γ.2 computed N ∧ Core.Red Γ.1 Γ.2 body Z := by sorry

/-- Direct recursive admission accepts an independent field and a recursive
field in different constructors of the same block. -/
theorem mixedDirectRecursiveWitness :
    let familyType : Expr := .const 0 []
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (load next : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ b.recursive = true ∧
      m.former.index = 0 ∧ m.former.type = .sort (.succ .zero) ∧
      m.ctors = [load,next] ∧ load.numFields = 1 ∧ next.numFields = 1 ∧
      load.type = .pi (.sort .zero) familyType ∧ next.type = .pi familyType familyType ∧
      (∀ d ∈ h.declarations, Covered d) := by sorry

/-- A recursive list computation supplies a definition's declared type. -/
theorem userListEliminationWitness :
    let one : Level := .succ .zero
    let prop : Expr := .sort .zero
    let point : Expr := .pi prop (.bvar 0)
    let listType : Expr := .app (.const 0 [.zero]) prop
    let nil : Expr := .app (.const 1 [.zero]) prop
    let cons : Expr := Families.apps (.const 2 [.zero]) [prop,point,nil]
    let motive : Expr := .lam listType (.sort one)
    let minor : Expr := .lam prop (.lam listType (.lam (.sort one) (.bvar 0)))
    let arguments : List Expr := [prop,motive,prop,minor]
    let recursor : Expr := .const 3 [.succ one,.zero]
    let computed : Expr := Families.apps recursor (arguments ++ [cons])
    let recursiveCall : Expr := Families.apps recursor (arguments ++ [nil])
    let declaration : Point := ⟨4,.str .anonymous "listFoldType",0,computed,.definition point⟩
    let listAt (i : Nat) : Expr := .app (.const 0 [.param 0]) (.bvar i)
    let parameter : Expr := .sort (.succ (.param 0))
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (nilCtor consCtor : Families.Constructor),
      h.declarations = [.point declaration,.family b] ∧ b.members = [m] ∧
      b.numParams = 1 ∧ b.numUniverses = 1 ∧ b.recursive = true ∧ b.large = true ∧
      m.numIndices = 0 ∧ m.former.index = 0 ∧ m.recursor.index = 3 ∧
      m.former.type = .pi parameter parameter ∧
      m.ctors = [nilCtor,consCtor] ∧ nilCtor.index = 1 ∧ consCtor.index = 2 ∧
      nilCtor.type = .pi parameter (listAt 0) ∧
      consCtor.type = .pi parameter (.pi (.bvar 0) (.pi (listAt 1) (listAt 2))) ∧
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 computed recursiveCall ∧ Core.Red Γ.1 Γ.2 recursiveCall prop := by sorry

/-- A function field gives a recursive call beneath a lambda. The
identity declaration converts between the types computed by the two calls. -/
theorem functionFieldEliminationWitness :
    let tag : Expr := .const 0 []
    let left : Expr := .const 1 []
    let tree : Expr := .const 4 []
    let fieldType : Expr := .pi tag tree
    let motive : Expr := .lam tree (.sort (.succ .zero))
    let minor : Expr := .lam fieldType (.lam tag
      (.lam (.pi tag (.sort (.succ .zero))) (.app (.bvar 0) (.bvar 1))))
    let recursor : Expr := .const 6 [.succ (.succ .zero)]
    let compute (f : Expr) := Families.apps recursor
      [motive,minor,Families.apps (.const 5 []) [f,left]]
    let recur (f : Expr) := Families.apps recursor [motive,minor,.app f left]
    let type : Expr := .pi fieldType (.pi (compute (.bvar 0)) (recur (.bvar 1)))
    let body : Expr := .lam fieldType (.lam (compute (.bvar 0)) (.bvar 0))
    let declaration : Point := ⟨7,.str .anonymous "treeFieldId",0,type,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (tagBlock b : Families.Block)
      (tagMember m : Families.Member) (tagLeft tagRight ctor : Families.Constructor),
      h.declarations = [.point declaration,.family b,.family tagBlock] ∧
      tagBlock.members = [tagMember] ∧ tagMember.ctors = [tagLeft,tagRight] ∧
      tagMember.former.index = 0 ∧ tagMember.former.type = .sort (.succ .zero) ∧
      tagLeft.index = 1 ∧ tagRight.index = 2 ∧ tagLeft.type = tag ∧ tagRight.type = tag ∧
      b.members = [m] ∧ m.ctors = [ctor] ∧ b.recursive = true ∧
      m.former.index = 4 ∧ m.former.type = .sort (.succ .zero) ∧
      m.recursor.index = 6 ∧ ctor.index = 5 ∧
      ctor.type = .pi fieldType (.pi tag tree) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (compute (.fvar 0 fieldType)) (recur (.fvar 0 fieldType)) := by sorry

/-- An indexed recursive proposition over a user-defined Peano type passes
admission. The step minor returns the induction hypothesis, so the step
equation's recursive call reduces in turn by the refl equation. -/
theorem userRecursiveIndexedWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let le (a b : Expr) : Expr := .app (.app (.const 4 []) a) b
    let reflZ : Expr := .app (.const 5 []) Z
    let stepZZ : Expr := .app (.app (.app (.const 6 []) Z) Z) reflZ
    let motive : Expr := .lam N (.lam (le Z (.bvar 0)) (le Z Z))
    let stepMinor : Expr := .lam N (.lam (le Z (.bvar 0)) (.lam (le Z Z) (.bvar 0)))
    let body : Expr := Families.apps (.const 7 []) [Z,motive,reflZ,stepMinor,.app S Z,stepZZ]
    let d : Point := ⟨8,.str .anonymous "leRefl",0,le Z Z,.theoremDecl body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (peano b : Families.Block) (pm m : Families.Member)
      (zero succ refl step : Families.Constructor),
      h.declarations = [.point d,.family b,.family peano] ∧
      peano.recursive = true ∧ peano.members = [pm] ∧ pm.ctors = [zero,succ] ∧
      pm.former.index = 0 ∧ pm.former.type = .sort (.succ .zero) ∧
      zero.index = 1 ∧ zero.type = N ∧ succ.index = 2 ∧ succ.type = .pi N N ∧
      canonical h.declarations 0 = none ∧
      b.recursive = true ∧ b.numUniverses = 0 ∧ b.numParams = 1 ∧ b.large = false ∧
      b.members = [m] ∧ m.numIndices = 1 ∧ m.ctors = [refl,step] ∧
      m.former.index = 4 ∧ refl.index = 5 ∧ step.index = 6 ∧ m.recursor.index = 7 ∧
      refl.numFields = 0 ∧ step.numFields = 2 ∧
      m.former.type = .pi N (.pi N (.sort .zero)) ∧
      refl.type = .pi N (le (.bvar 0) (.bvar 0)) ∧
      step.type = .pi N (.pi N (.pi (le (.bvar 1) (.bvar 0)) (le (.bvar 2) (.app S (.bvar 1))))) ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .ordinary body reduct ∧
        Core.Red Γ.1 Γ.2 reduct reflZ) := by sorry

/-- An admitted polymorphic List block authenticates both constructor names
and has a public model. -/
theorem reservedListWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (nil cons : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [nil,cons] ∧
      b.numParams = 1 ∧ b.numUniverses = 1 ∧ b.recursive = true ∧
      canonical h.declarations m.former.index = some ConLeche.listName ∧
      canonical h.declarations nil.index = some ConLeche.listNilName ∧
      canonical h.declarations cons.index = some ConLeche.listConsName ∧
      Γ.1.stringAddress nil.index = some .listNil ∧ Γ.1.stringAddress cons.index = some .listCons ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- The admitted Nat.add definition reduces two literals, and the same
covered history has a public model. -/
theorem reservedNatAddWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natAddName ∧
      canonical h.declarations p.index = some ConLeche.natAddName ∧
      Γ.1.natOpClass p.index = 1 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 2) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- An admitted source history containing the protected Nat.ble, with literal reductions to both
Bool constructors and a model of its constants. -/
theorem reservedNatBleWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natBleName ∧
      canonical h.declarations p.index = some ConLeche.natBleName ∧
      Γ.1.natOpClass p.index = 9 ∧ Γ.1.boolCtorAddress 17 = some true ∧
      Γ.1.boolCtorAddress 16 = some false ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 0) (.natLit 0)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.const 16 []) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- The exact Nat.beq point in a covered history, with both Boolean results. -/
theorem reservedNatBeqWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natBeqName ∧
      canonical h.declarations p.index = some ConLeche.natBeqName ∧
      Γ.1.natOpClass p.index = 8 ∧ Γ.1.boolCtorAddress 17 = some true ∧
      Γ.1.boolCtorAddress 16 = some false ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 0) (.natLit 0)) (.const 17 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.const 16 []) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.const 16 []) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- The exact Nat.mul point in a covered history, reducing 1 * 1. -/
theorem reservedNatMulWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natMulName ∧
      canonical h.declarations p.index = some ConLeche.natMulName ∧
      Γ.1.natOpClass p.index = 3 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- The exact Nat.pow point, reducing 2 to the zero power in a covered history. -/
theorem reservedNatPowWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natPowName ∧
      canonical h.declarations p.index = some ConLeche.natPowName ∧
      Γ.1.natOpClass p.index = 7 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 0)) (.natLit 1) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- The exact Nat.sub point, with ordinary and truncated literal reductions. -/
theorem reservedNatSubWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natSubName ∧
      canonical h.declarations p.index = some ConLeche.natSubName ∧
      Γ.1.natOpClass p.index = 2 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 2) (.natLit 1)) (.natLit 1) ∧
      Core.Red Γ.1 Γ.2 (Core.Primitive.app₂ p.index (.natLit 1) (.natLit 2)) (.natLit 0) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

/-- A definition checked on a Nat literal exercises the successor iota row.
The same covered history witnesses literal typing and both directions of
literal/constructor conversion. -/
theorem reservedNatLiteralWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) (.natLit 2)
    let d : Point := ⟨4,.str .anonymous "predTwo",0,N,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      Core.Check Γ.1 Γ.2 (.natLit 2) N ∧ Core.Recursive.Full Γ.1 Γ.2 (.infer (.natLit 2) N) ∧
      Core.Red Γ.1 Γ.2 (.natLit 0) Z ∧
      Core.Red Γ.1 Γ.2 (.natLit 2) (.app S (.natLit 1)) ∧
      Core.Red Γ.1 Γ.2 (.app S (.natLit 1)) (.natLit 2) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .succ body reduct ∧
        Core.Red Γ.1 Γ.2 reduct (.natLit 1)) := by sorry

/-- The successor iota row fires on a constructor application, using packing
for its natural safety premise. -/
theorem nonLiteralSuccessorIotaWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let S : Expr := .const 2 []
    let motive : Expr := .lam N N
    let pred : Expr := .lam N (.lam N (.bvar 1))
    let major : Expr := .app S (.natLit 1)
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) Z) pred) major
    let d : Point := ⟨4,.str .anonymous "predSuccOne",0,N,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      (∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .succ body reduct ∧
        Core.Red Γ.1 Γ.2 reduct (.natLit 1)) := by sorry

/-- Nat.zero realizes an axiom of type Nat in every interpretation of
the preceding canonical family. -/
theorem naturalAxiomWitness (V : Type _) [ConLeche.SetTheory V] :
    let N : Expr := .const 0 []
    let d : Point := ⟨4,.str .anonymous "n",0,N,.axiomDecl⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      (∀ e ∈ h.declarations, Covered e) ∧
      AxiomHypothesis V h.declarations := by sorry

/-- A single-constructor recursive Prop family can eliminate into Type.
The recursive field points to an earlier-accessibility proof for each
possible predecessor. The chosen relation is constantly false. -/
theorem recursivePropLargeEliminationWitness :
    let N : Expr := .const 0 []
    let Z : Expr := .const 1 []
    let prop : Expr := .sort .zero
    let one : Level := .succ .zero
    let falseProp : Expr := .pi prop (.bvar 0)
    let acc (i : Expr) := Expr.app (.const 4 []) i
    let fieldType : Expr := .pi N (.pi falseProp (acc (.bvar 1)))
    let field : Expr := .lam N (.lam falseProp (.app (.bvar 0) (acc (.bvar 1))))
    let motive : Expr := .lam N (.lam (acc (.bvar 0)) (.sort one))
    let minor : Expr := .lam N (.lam fieldType (.lam (.pi N (.pi falseProp (.sort one))) prop))
    let major : Expr := Families.apps (.const 5 []) [Z,field]
    let computed : Expr := Families.apps (.const 6 [.succ one]) [motive,minor,Z,major]
    let declaration : Point := ⟨7,.str .anonymous "accLarge",0,computed,.definition falseProp⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (peano b : Families.Block)
      (pm m : Families.Member) (zero succ ctor : Families.Constructor),
      h.declarations = [.point declaration,.family b,.family peano] ∧
      peano.recursive = true ∧ peano.members = [pm] ∧ pm.ctors = [zero,succ] ∧
      pm.former.index = 0 ∧ pm.former.type = .sort one ∧
      zero.index = 1 ∧ zero.type = N ∧ succ.index = 2 ∧ succ.type = .pi N N ∧
      b.numParams = 0 ∧ b.numUniverses = 0 ∧ b.recursive = true ∧ b.large = true ∧
      b.members = [m] ∧ m.ctors = [ctor] ∧ m.numIndices = 1 ∧ ctor.numFields = 2 ∧
      m.former.index = 4 ∧ ctor.index = 5 ∧ m.recursor.index = 6 ∧
      m.former.type = .pi N prop ∧ ctor.type = .pi N (.pi fieldType (acc (.bvar 1))) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 computed prop := by sorry

/-- A binary tree's node equation supplies two recursive calls as the
domain and codomain of a computed function type used in admission. -/
theorem binaryTreeEliminationWitness :
    let tree : Expr := .const 0 []
    let leaf : Expr := .const 1 []
    let node (a b : Expr) := Families.apps (.const 2 []) [a,b]
    let prop : Expr := .sort .zero
    let one : Level := .succ .zero
    let motive : Expr := .lam tree (.sort one)
    let minor : Expr := .lam tree (.lam tree (.lam (.sort one) (.lam (.sort one) (.pi (.bvar 1) (.bvar 1)))))
    let call (major : Expr) := Families.apps (.const 3 [.succ one]) [motive,prop,minor,major]
    let right : Expr := node leaf leaf
    let computed : Expr := call (node leaf right)
    let declaration : Point := ⟨4,.str .anonymous "treeFoldType",0,computed,.definition
      (.lam prop (.lam prop (.bvar 1)))⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
      (m : Families.Member) (tip branch : Families.Constructor),
      h.declarations = [.point declaration,.family b] ∧
      b.numParams = 0 ∧ b.numUniverses = 0 ∧ b.recursive = true ∧ b.large = true ∧
      b.members = [m] ∧ m.ctors = [tip,branch] ∧ m.numIndices = 0 ∧
      m.former.index = 0 ∧ tip.index = 1 ∧ branch.index = 2 ∧ m.recursor.index = 3 ∧
      tip.numFields = 0 ∧ branch.numFields = 2 ∧
      m.former.type = .sort one ∧ tip.type = tree ∧ branch.type = .pi tree (.pi tree tree) ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 computed (.pi (call leaf) (call right)) ∧
      Core.Red Γ.1 Γ.2 (call leaf) prop ∧
      Core.Red Γ.1 Γ.2 (call right) (.pi (call leaf) (call leaf)) := by sorry

/-- All three standard axioms and the four quotient entries occur in a single covered
history with no nonstandard axioms. -/
theorem allStandardAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ),
      (∀ d ∈ h.declarations, Covered d) ∧ StandardAxiomsOnly h.declarations ∧
      (∀ name ∈ [ConLeche.propextName, ConLeche.choiceName, ConLeche.quotSoundName],
        ∃ p : Point, Declaration.point p ∈ h.declarations ∧ p.name = name ∧ p.value = .axiomDecl) ∧
      (∀ k : QuotientPackage.Part, ∃ q : QuotientEntry,
        Declaration.quotient q ∈ h.declarations ∧ q.part = k) ∧
      (∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) := by sorry

namespace PublicIotaWitness

/-- A user enum declared after canonical Eq has distinct constructor values.
Its recursor with motive `fun _ => Choice` computes the swapped minors in `Sort 1`. -/
theorem publicIotaWitness (V : Type _) [ConLeche.SetTheory V] :
    let name : ConLeche.Name := .str .anonymous "Choice"
    let ch : ConLeche.Expr := .const name []
    let lf : ConLeche.Expr := .const (name.str "left") []
    let rt : ConLeche.Expr := .const (name.str "right") []
    let recExpr : ConLeche.Expr := .const (name.str "rec") [.succ .zero]
    let call (major : ConLeche.Expr) : ConLeche.Expr := .app (.app (.app (.app recExpr (.lam ch ch)) rt) lf) major
    ∃ (Γ : Families.Context) (h : Admitted Γ) (eqB choiceB : Families.Block),
      h.declarations = [.family choiceB,.family eqB] ∧
      (∀ d ∈ h.declarations, Covered d) ∧ StandardAxiomsOnly h.declarations ∧
      let C (c : ConLeche.ConstantInfo) := c ∈ ConLeche.constantsOf (translate h.declarations)
      ConLeche.DeclaresEq C ∧
      (∃ caps, C (.indInfo ⟨name,[],.sort (.succ .zero)⟩ caps)) ∧
      C (.ctorInfo ⟨name.str "left",[],ch⟩ 0 0 name) ∧
      C (.ctorInfo ⟨name.str "right",[],ch⟩ 0 0 name) ∧
      (∃ type k rules, rules.length = 2 ∧ C (.recInfo ⟨name.str "rec",[.num .anonymous 0],type⟩ 3 3 k rules)) ∧
      (∃ model, ConLeche.IsModel V model C) ∧
      ∀ model, ConLeche.IsModel V model C →
        ∀ φ, ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf ≠
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call lf) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ rt ∧
            ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (call rt) =
              ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ lf := by sorry

end PublicIotaWitness

/-- The exact shift-left point reduces 1 shifted by 1, and 0 shifted by 2^48.
The latter shift exceeds the two-limb count of the ordinary row
(vlean-circuit/src/rule/shift.rs:26–30,45–65). -/
theorem reservedNatShiftLeftWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natShiftLeftName ∧
      canonical h.declarations p.index = some ConLeche.natShiftLeftName ∧
      Γ.1.natOpClass p.index = 13 ∧ (∀ d ∈ h.declarations, Covered d) ∧
      Core.Red Γ.1 Γ.2 (Primitive.app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 2) ∧
      Core.Red Γ.1 Γ.2 (Primitive.app₂ p.index (.natLit 0) (.natLit (2^48))) (.natLit 0) ∧
      ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

end VLean.TermAdmission
