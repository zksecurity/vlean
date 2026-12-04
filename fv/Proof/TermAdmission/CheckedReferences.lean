import Spec.CoreSoundness.RecursiveRecursor
import Proof.CoreSoundness.LiteralSupport

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

-- A Check of an open expression may stop at a free variable. Its annotation
-- disappears from this predicate until the closed-declaration bound is used.
private def CheckedNames (E : ConLeche.Env) (names : Names) : Expr → Prop
  | .const c _ => (E.find? (names.constant c)).isSome
  | .proj c _ x => (E.find? (names.constant c)).isSome ∧ CheckedNames E names x
  | .app f x | .lam f x | .pi f x => CheckedNames E names f ∧ CheckedNames E names x
  | .letE t v b => CheckedNames E names t ∧ CheckedNames E names v ∧ CheckedNames E names b
  | .natLit _ => ConLeche.natLitStored E = true
  | .strLit _ => ConLeche.strLitStored E = true
  | _ => True

private theorem namesBeforeInst {E n e xs k t} (h : Inst e xs k t) :
    CheckedNames E n t → CheckedNames E n e := by
  induction h <;> simp_all [CheckedNames]

private def checkClaim (E : ConLeche.Env) (n : Names) : Core.Recursive.Fact → Prop
  | .check e _ => CheckedNames E n e
  | _ => True

private theorem checkedNames {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : ConLeche.Model.EnvModel V E) {s : Environment} {ds : RecursorRows.Declarations}
    {n : Names} (ag : EnvironmentAgreement s n E) {f : Core.Recursive.Fact}
    (h : CoreSoundness.Recursive.Full s ds f) : checkClaim E n f := by
  have found {c u t q} (h : s.constType c u t q) : (E.find? (n.constant c)).isSome := by
    obtain ⟨ci,hit,_⟩ := ag.typeLookup _ _ _ _ h
    rw [hit]; rfl
  induction h with
  | step inputs row premises ih =>
    cases row <;> try trivial
    case core row =>
      cases row <;> try trivial
      case check_proj =>
        obtain ⟨ty,_,_,_,_,_,_,_,us,_,_,_,_,_,_,_,_,_,typed,_,_,_,_,_,_,_,_,_,_,fty,_⟩ :=
          ‹ProjectionRows.TypeRowWith ..›
        exact ⟨found fty,ih (.check _ ty) typed⟩
      case base rule =>
        cases rule <;> try trivial
        case check_const => exact found (by assumption)
        case check_nat => exact LiteralSupport.natStored m ag (by assumption)
        case check_string => exact LiteralSupport.stringStored m ag (by assumption)
        all_goals
          have refs {e t} (h : Core.Recursive.Check inputs e t) : CheckedNames E n e :=
            ih (.check e t) h
          first
          | exact ⟨refs (by assumption),refs (by assumption)⟩
          | exact ⟨refs (by assumption),namesBeforeInst (by assumption) (refs (by assumption))⟩
          | exact ⟨refs (by assumption),refs (by assumption),namesBeforeInst (by assumption) (refs (by assumption))⟩

-- All constant references in a checked, closed declaration resolve in its
-- modeled prefix, including projection owners and implicit literal packages.
theorem closedCheckResolves {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : ConLeche.Model.EnvModel V E) {s : Environment} {ds : RecursorRows.Declarations}
    {n : Names} (ag : EnvironmentAgreement s n E) {e t : Expr}
    (check : Checked.Check s ds e t) (closed : e.fvb = 0) :
    (term n id e).constsResolve E = true := by
  have refs := checkedNames m ag check
  change CheckedNames E n e at refs
  clear check
  induction e <;> simp_all [CheckedNames,Expr.fvb,term,ConLeche.Expr.constsResolve,
    ConLeche.natLitStored,ConLeche.strLitStored]

end VLean.AdmissionSoundness
