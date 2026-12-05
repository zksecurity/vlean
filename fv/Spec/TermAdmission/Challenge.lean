/-
soundness builds a set model for a covered admitted history whose axioms are
satisfiable in sequence. Each axiom choice can depend on the interpretation
of the preceding declarations and must allow the later choices. The model
interprets the resulting valuation and every published type. FullClaims gives
the semantics of scoped core derivations. The final conjunct rules out
checking a closed term at the literal type ∀ p : Prop, p.

Coverage includes unprotected points and the four supported protected points.
It permits quotient steps wherever their preceding canonical Eq is available.
Covered histories cannot supply a canonical Eq yet because families and
points named Eq are excluded. The family and quotient clauses of Admitted
and Interprets support the witnesses and later extensions.
familyWitness reaches a nonrecursive unindexed enumeration from empty.
quotientWitness checks all four members from a separately supplied context
with Eq's type.

dependentAxiomsWitness chooses P to realize a later axiom of
type P. universalAxiomCounterexample rules out a choice at ∀ p : Prop, p.
protectedPointWitness admits each supported protected point and a use of it.

Admission premise not yet implemented in Rust     Rule
Read canonical Quot.mk                            QuotientStep for Quot.lift
Check the stripped annotation is a type            FamilyStep (Opens.pi, when changed)

The term rules mirror rule.rs, rule/{family,inductive,quotient}.rs and
store.rs::slot_air in crates/vlean-circuit by inspection at
e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845, without a differential CI check.
crates/vlean-hash/src/reserved_pins.rs supplies the protected spellings.
verify.py checks the explicit protected point values against tests/lean/*.ndjson
and checks the statements with comparator. The other protected points and
protected families lack canonical records in this spec.
-/
import Spec.TermAdmission.Semantics
import Spec.CoreSoundness.RecursiveRecursor

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, Covered d)
    (ax : Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty)) :
    ∃ (a : Nat → List Nat → V) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      (∀ φ r, Recursive.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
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

theorem outParamWitness (V : Type _) [ConLeche.SetTheory V] :
    let A : Expr := .sort (.param 0)
    let w : Point := ⟨0,.str .anonymous "outParam",1,.pi A A,.definition (.lam A (.bvar 0))⟩
    let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ), h.declarations = [.point alias,.point w] ∧
      canonical h.declarations 0 = some w.name ∧ Reserved.annotations (canonical h.declarations) 0 = some 1 ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := by sorry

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
      PublishedTypes V g₄ n E m ∧ ∀ φ r, Recursive.FullClaims V g₄.1 g₄.2 n E m φ r := by sorry

theorem familyWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (l r : Families.Constructor),
      h.declarations = [.family b] ∧ b.members = [m] ∧ m.ctors = [l,r] ∧ l.index ≠ r.index ∧
      Γ.2.recItem m.recursor.index 0 l.numFields l.index l.rhs ∧
      Γ.2.recItem m.recursor.index 1 r.numFields r.index r.rhs := by sorry

end VLean.TermAdmission
