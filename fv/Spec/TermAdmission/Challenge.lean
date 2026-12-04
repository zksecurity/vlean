/- A history of ordinary point declarations has a con-leche model for every
realizer of its axioms. The same model validates the full strengthened core
relation and every published type. No closed subject checks at the literal
type ∀ p : Prop, p. FullClaims gives the general semantic statement for scoped
derivations. Ordinary names may be renamed by their indices. The
admission relation authenticates protected names by their declaration values.
ordinarySoundness and pointSoundness use the same history induction.
protectedPointWitness admits each of the four protected points covered by
pointSoundness: optParam, outParam, semiOutParam and eagerReduce. A subsequent
definition uses the first at its universe parameter, and only eagerReduce sets
the eager reduction flag. outParamWitness also checks the annotation arity.
The ordinary point witness admits an axiom and a definition whose body reads it. The
family witness reaches a two-constructor enumeration from the empty context
and publishes both recursor equations in constructor order.

PointDeclarations, QuotientAdmission and Families state term judgments over the
preceding context. Their Rust sources are rule.rs, rule/{quotient,inductive,family}.rs
and the reserved-name checks in store.rs, inspected at accc4236a265b9d4078b848cd3bd99dc85f6b112. The reserved spellings come from
vlean-hash/src/reserved_pins.rs. Reserved gives explicit declaration values for the four supported protected
points. verify.py checks every occurrence in the Lean exports under tests/lean. Other protected point
and family declarations currently have no matching record.
The family and quotient clauses of Admitted and Interprets support the witnesses
and future extensions; the two general soundness theorems require point histories.
The quotient witness starts from a context that publishes the Eq type and
identifies it as inductive. Its model stores con-leche's Eq and the four
canonical quotient records. Each step checks its type in the preceding
context. The current family rule covers one nonrecursive, unindexed family.
A quotient history from empty requires an indexed family rule for Eq. -/
import Spec.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem pointWitness (V : Type _) [ConLeche.SetTheory V] :
    let A : Point := ⟨0, .str .anonymous "A", 0, .sort (.succ .zero), .axiomDecl⟩
    let alias : Point := ⟨1, .str .anonymous "Alias", 0, A.type, .definition (.const 0 [])⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ), h.declarations = [.point alias, .point A] ∧
      (∀ d ∈ h.declarations, ∃ p, d = .point p ∧ p.name ∉ Reserved.protectedNames) ∧
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
      (∃ q, Γ.1.constType 0 0 A.type q) ∧ (∃ q, Γ.1.constType 1 0 alias.type q) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 []) q := by sorry

theorem ordinarySoundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (ordinary : ∀ d ∈ h.declarations, ∃ p, d = .point p ∧ p.name ∉ Reserved.protectedNames)
    (a : Nat → List Nat → V) (real : Realizers V h.declarations a) :
    ∃ (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      (∀ φ r, Recursive.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Checked.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by sorry

/-- The three annotation wrappers with closed signatures and eagerReduce may
occur among ordinary points. Each definition checks in the preceding context. -/
theorem pointSoundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (points : ∀ d ∈ h.declarations, ∃ p, d = .point p ∧ (p.name ∈ Reserved.protectedNames →
      p.name ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
        .str .anonymous "semiOutParam", ConLeche.eagerReduceName]))
    (a : Nat → List Nat → V) (real : Realizers V h.declarations a) :
    ∃ (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      (∀ φ r, Recursive.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Checked.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by sorry

theorem outParamWitness (V : Type _) [ConLeche.SetTheory V] :
    let A : Expr := .sort (.param 0)
    let w : Point := ⟨0,.str .anonymous "outParam",1,.pi A A,.definition (.lam A (.bvar 0))⟩
    let alias : Point := ⟨1,.str .anonymous "Alias",1,w.type,.definition (.const 0 [.param 0])⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ), h.declarations = [.point alias,.point w] ∧
      canonical h.declarations 0 = some w.name ∧ Reserved.annotations (canonical h.declarations) 0 = some 1 ∧
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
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
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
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
