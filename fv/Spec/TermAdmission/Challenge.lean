/-
soundness builds a set model for a covered admitted history whose axioms are
satisfiable in sequence. Each axiom choice can depend on the interpretation
of the preceding declarations and must allow the later choices. The model
interprets the resulting valuation and every published type, and supplies
the core agreements. FullClaims gives
the semantics of scoped core derivations. The final conjunct rules out
checking a closed term at the literal type ∀ p : Prop, p.

Coverage includes ordinary points and the four supported protected points
optParam, outParam, semiOutParam and eagerReduce. It includes authenticated
Eq and Bool, the four quotient steps, and families without protected entries,
including the indexed, empty, direct, direct recursive and general recursive
cases, each with a single member. For a general recursive family the model
gives sets at the indices, closed under constructors, with a recursor
satisfying its equations. The conclusion does not assert least fixed points.
Reserved Nat, List, String, Char and the arithmetic
primitives are not covered. Covered histories leave natAddress, natCtorAddress,
natOpClass and stringAddress unset. Bool roles can be set, but the arithmetic
rules reading them also require a Nat operation class. Those rules remain
conditional in core soundness under its agreements.
Sequential ranges over interpretations consistent with earlier choices,
not only least fixed points. An axiom that is satisfiable only in a least
model need not satisfy this hypothesis.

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
reservedNatWitness admits canonical Nat through the direct recursive
rule and reads its three roles. Reserved Nat is not covered by soundness.
userRecursiveEliminationWitness admits an unprotected recursive family.
Its successor equation computes both a definition's declared type and its value.
mixedDirectRecursiveWitness admits a block with both a recursive constructor
and a constructor with an independent field.
propFamilyWitness exercises a covered Prop family with fields but without
large elimination. indexedFamilyWitness exercises a covered indexed family.

dependentAxiomsWitness chooses P to realize a later axiom of
type P. universalAxiomCounterexample rules out a choice at ∀ p : Prop, p.
protectedPointWitness admits each supported protected point and a use of it.

Admission premise not yet implemented in Rust     Rule
Read canonical Quot.mk                            QuotientStep for Quot.lift
Check the stripped annotation is a type            Opens.pi.typed, when changed
Check opened index domains are types               IndexedFormerOpening.indexDomainSorts
Close equations over recursor universes            FamilyStep.bodies
Separate earlier recursive fields                 RecursiveConstructor.shape (RecursiveSeparation)

The direct and empty paths are the cases in rule/inductive.rs. Its field
axiom-set checks are outside the term-level abstraction.

The term rules mirror rule.rs, rule/{family,inductive,quotient}.rs and
store.rs::slot_air in crates/vlean-circuit by inspection at
e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845, without a differential CI check.
crates/vlean-hash/src/reserved_pins.rs supplies the protected spellings.
verify.py compares the explicit point records and family identities against
tests/lean/*.ndjson, checks Eq and Nat against con-leche's kernel pins, and
runs comparator. Bool and Eq identities are reachable by admission.
Nat's structural identity is reachable through direct recursive admission.
List is not covered.
Char and String require authenticated dependencies not modelled here.
AutoParam refers to Lean.Syntax and is not one of the four point records.
-/
import Spec.TermAdmission.Semantics
import Spec.CoreSoundness.Claims

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (ax : Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty)) :
    ∃ (a : Nat → List Nat → V) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      CoreSoundness.Agreements Γ.1 Γ.2 n E ∧
      (∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Core.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by sorry

/-- The choice for P allows a later choice at the dependent axiom h. -/
theorem dependentAxiomsWitness (V : Type _) [ConLeche.SetTheory V] :
    let P : Point := ⟨0,.str .anonymous "P",0,.sort .zero,.axiomDecl⟩
    let h : Point := ⟨1,.str .anonymous "h",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      Sequential V run.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

/-- A type can pass admission as an axiom while having no possible value. -/
theorem universalAxiomCounterexample (V : Type _) [ConLeche.SetTheory V] :
    let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
    ∃ (Γ : Families.Context) (run : Admitted Γ), run.declarations = [.point bad] ∧
      (∀ d ∈ run.declarations, Covered d) ∧
      ¬ Sequential V run.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

/-- Each supported protected definition can be the first admission and supply
the polymorphic body of a second declaration. The eager flag follows its name. -/
theorem protectedPointWitness (V : Type _) [ConLeche.SetTheory V] (k : ConLeche.Name)
    (supported : k ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    ∃ (w : Point) (Γ : Families.Context) (h : Admitted Γ),
      let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
      h.declarations = [.point alias,.point w] ∧ w.index = 0 ∧ w.name = k ∧ w.universes = 1 ∧
      canonical h.declarations 0 = some k ∧ Γ.1.eagerReduce 0 = decide (k = ConLeche.eagerReduceName) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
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
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 body refl ∧
      ∃ (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
        PublishedTypes V Γ n E m ∧ CoreSoundness.Agreements Γ.1 Γ.2 n E ∧
        ∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n E m φ r := by sorry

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
theorem familyEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
    let choice : Expr := .const 0 []
    let left : Expr := .const 1 []
    let right : Expr := .const 2 []
    let motive : Expr := .lam choice choice
    let body : Expr := .app (.app (.app (.app (.const 3 [.succ .zero]) motive) right) left) right
    let d : Point := ⟨4,.str .anonymous "select",0,choice,.definition body⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 body left ∧ ∃ q, Γ.1.constValue d.index body q := by sorry

/-- An axiom of a covered family's type is satisfiable in sequence. -/
theorem familyAxiomWitness (V : Type _) [ConLeche.SetTheory V] :
    let d : Point := ⟨4,.str .anonymous "picked",0,.const 0 [],.axiomDecl⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.point d,.family b] ∧
      (∀ x ∈ h.declarations, Covered x) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

/-- Indexed equality is reachable under its authenticated family identity. -/
theorem reservedEqWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 1 = some ConLeche.eqReflName ∧
      Γ.2.isInd 0 = true := by sorry

/-- A proposition with two field-bearing constructors does not support
large elimination. The family is covered and requires no axiom choice. -/
theorem propFamilyWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
        (m : Families.Member) (l r : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧
      m.former.type = .sort .zero ∧ l.numFields = 1 ∧ r.numFields = 1 ∧ b.large = false ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

/-- An indexed family is reachable under the soundness coverage condition. -/
theorem indexedFamilyWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.numIndices = 1 ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

/-- Direct recursive admission authenticates Nat and publishes all three roles. -/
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
theorem quotientLiftHistoryWitness (V : Type _) [ConLeche.SetTheory V] :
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
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Check Γ.1 Γ.2 value carrier ∧
      Core.Red Γ.1 Γ.2 body point := by sorry

/-- Eq.rec reduces on refl in an admitted theorem over canonical Eq. -/
theorem reservedEqEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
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
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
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
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Γ.1.kind 3 = .axiomSlot ∧
      ∃ reduct, Core.Recursive.UsesIota Γ.1 Γ.2 .k body reduct ∧
      Core.Red Γ.1 Γ.2 reduct proof := by sorry

/-- Bool.rec selects its second branch when the major premise is Bool.true. -/
theorem reservedBoolEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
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
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 body low := by sorry

/-- The same authenticated Bool block satisfies both the family and direct
admission certificates from empty. -/
theorem reservedBoolBothArmsWitness (V : Type _) [ConLeche.SetTheory V] :
    let roles := Reserved.roles (canonical [])
    let annotations := Reserved.annotations (canonical [])
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      h.declarations = [.family b] ∧ b.members = [m] ∧
      Γ = Families.published roles Core.Admission.empty b ∧
      canonical h.declarations 0 = some ConLeche.boolName ∧
      Γ.1.boolCtorAddress 1 = some false ∧ Γ.1.boolCtorAddress 2 = some true ∧
      Families.IndexedMember roles annotations (Families.withColumns Core.Admission.empty b roles) b m ∧
      Families.DirectMember roles annotations (Families.withColumns Core.Admission.empty b roles) b m ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

/-- A user-defined successor equation computes a type used by point admission. -/
theorem userRecursiveEliminationWitness (V : Type _) [ConLeche.SetTheory V] :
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
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      Core.Red Γ.1 Γ.2 computed N ∧ Core.Red Γ.1 Γ.2 body Z := by sorry

/-- Direct recursive admission accepts an independent field and a recursive
field in different constructors of the same block. -/
theorem mixedDirectRecursiveWitness (V : Type _) [ConLeche.SetTheory V] :
    let familyType : Expr := .const 0 []
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member)
      (load next : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ b.recursive = true ∧
      m.former.index = 0 ∧ m.former.type = .sort (.succ .zero) ∧
      m.ctors = [load,next] ∧ load.numFields = 1 ∧ next.numFields = 1 ∧
      load.type = .pi (.sort .zero) familyType ∧ next.type = .pi familyType familyType ∧
      (∀ d ∈ h.declarations, Covered d) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

end VLean.TermAdmission
