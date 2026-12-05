/-
soundness models every admitted point history whose axioms are satisfiable
in sequence. Each choice can depend on the preceding model and must allow
the later choices. The model realizes the resulting valuation and every
published type. It supplies the core agreements and hence FullClaims.
The consistency corollary excludes a closed check at ∀ p : Prop, p.

Only the four explicit protected records can be admitted under protected
names. Point publication supplies no inductive, literal, arithmetic or
quotient declarations. Their specialized rules have conditional core
soundness only. Projection congruence, unlike projection typing and
reduction, needs no declaration. The witnesses exercise dependent and
impossible axiom choices and a use of each supported protected definition.

The point rule and reserved-name premise mirror Rule::admission and slot_air
in PR #62 (e26f0ca3) by inspection, with no differential CI check.
crates/vlean-hash/src/reserved_pins.rs supplies the protected spellings.
verify.py checks the explicit protected point values against tests/lean/*.ndjson
and checks the statements with comparator. AutoParam refers to Lean.Syntax
and is not one of the explicit records.
-/
import Spec.TermAdmission.Semantics
import Spec.CoreSoundness.Claims

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem soundness (V : Type _) [ConLeche.SetTheory V] (Γ : Context) (h : Admitted Γ)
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
    ∃ (Γ : Context) (run : Admitted Γ), run.declarations = [.point h,.point P] ∧
      Sequential V run.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

/-- A type can pass admission as an axiom while having no possible value. -/
theorem universalAxiomCounterexample (V : Type _) [ConLeche.SetTheory V] :
    let bad : Point := ⟨0,.str .anonymous "Bad",0,.pi (.sort .zero) (.bvar 0),.axiomDecl⟩
    ∃ (Γ : Context) (run : Admitted Γ), run.declarations = [.point bad] ∧
      ¬ Sequential V run.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) := by sorry

/-- Each supported protected definition can be the first admission and supply
the polymorphic body of a second declaration. The eager flag follows its name. -/
theorem protectedPointWitness (V : Type _) [ConLeche.SetTheory V] (k : ConLeche.Name)
    (supported : k ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
      .str .anonymous "semiOutParam", ConLeche.eagerReduceName]) :
    ∃ (w : Point) (Γ : Context) (h : Admitted Γ),
      let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
      h.declarations = [.point alias,.point w] ∧ w.index = 0 ∧ w.name = k ∧ w.universes = 1 ∧
      canonical h.declarations 0 = some k ∧ Γ.1.eagerReduce 0 = decide (k = ConLeche.eagerReduceName) ∧
      Sequential V h.declarations.reverse [] (fun _ _ => ConLeche.SetTheory.empty) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 [.param 0]) q := by sorry

end VLean.TermAdmission
