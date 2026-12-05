/-
soundness builds a set model for a covered admitted history whose axioms are
satisfiable in sequence. Each axiom choice can depend on the interpretation
of the preceding declarations and must allow the later choices. The model
interprets the resulting valuation and every published type, and supplies
the core agreements. FullClaims gives
the semantics of scoped core derivations. The final conjunct rules out
checking a closed term at the literal type ∀ p : Prop, p.

Coverage includes ordinary and the four supported protected points and
nonrecursive family steps with no protected entry, including indexed, empty
and direct cases. In covered histories roles returns none and natAddress,
natCtorAddress, boolCtorAddress, natOpClass and stringAddress are unset, so
rules requiring Nat, Bool or String roles remain conditional in core
soundness under its agreements.
Sequential ranges over interpretations consistent with earlier choices,
not only least fixed points. An axiom that is satisfiable only in a least
model need not satisfy this hypothesis.

familyWitness reaches a block from empty and reads both equations.
familyEliminationWitness checks a use of the second equation of an admitted
enumeration. familyAxiomWitness exhibits a satisfiable axiom of a family
type. reservedBoolWitness and reservedEqWitness show admission of those
protected families, not their installation by the theorem. quotientWitness
checks all four members from a separately supplied prefix with Eq's type.
reservedNatWitness admits canonical Nat through the direct recursive
rule and reads its three roles. Reserved Nat is not covered by soundness.
The field and index witnesses exercise a covered Prop family without
large elimination and a covered indexed family, respectively.
A covered history still cannot supply canonical Eq.

dependentAxiomsWitness chooses P to realize a later axiom of
type P. universalAxiomCounterexample rules out a choice at ∀ p : Prop, p.
protectedPointWitness admits each supported protected point and a use of it.

Admission premise not yet implemented in Rust     Rule
Read canonical Quot.mk                            QuotientStep for Quot.lift
Check the stripped annotation is a type            Opens.pi.typed, when changed
Check opened index domains are types               IndexedFormerOpening.indexDomainSorts
Close equations over recursor universes            FamilyStep.bodies

The direct and empty paths are the cases in rule/inductive.rs. Its field
axiom-set checks are outside the term-level abstraction.

The term rules mirror rule.rs, rule/{family,inductive,quotient}.rs and
store.rs::slot_air in crates/vlean-circuit by inspection at
e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845, without a differential CI check.
crates/vlean-hash/src/reserved_pins.rs supplies the protected spellings.
verify.py compares the explicit point records and family identities against
tests/lean/*.ndjson, checks Eq and Nat against con-leche's kernel pins, and
runs comparator. Bool and Eq identities are reachable by admission.
Nat is reachable through direct recursive admission. List is not covered.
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
    let decl (i : Nat) (k : Core.Admission.QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,1,2⟩
    let known (count i : Nat) := ([ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName,
      ConLeche.quotLiftName].take count)[i]?
    ∃ (g₀ g₁ g₂ g₃ g₄ : Families.Context) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      QuotientStep (known 1) g₀ (decl 1 .former) g₁ ∧ QuotientStep (known 2) g₁ (decl 2 .ctor) g₂ ∧
      QuotientStep (known 3) g₂ (decl 3 .lift) g₃ ∧ QuotientStep (known 4) g₃ (decl 4 .ind) g₄ ∧
      E.find? (n.constant 0) = some ConLeche.eqI ∧
      (∀ i k, (i,k) ∈ [(1,.former),(2,.ctor),(3,.lift),(4,.ind)] →
        E.find? (n.constant i) = some (ConLeche.quotPin (decl i k).quotKind)) ∧
      PublishedTypes V g₄ n E m ∧ ∀ φ r, CoreSoundness.FullClaims V g₄.1 g₄.2 n E m φ r := by sorry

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

end VLean.TermAdmission
