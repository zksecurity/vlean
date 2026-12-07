import Proof.Families.RecursorFit
import Proof.Families.SharedBinders
import ConLeche.Semantics.EvalKit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}

/-- A valuation on original binder indices and the valuation on a compacted
telescope need agree only on free variables in the current world. -/
theorem readAtWorld (w : World) (n : Names) (raw compact : Nat → V)
    (same : ∀ i, w.available i → compact (w.index i) = raw i)
    (t : Expr) (scope : Scoped w.available t) (ρ : Nat → V) :
    eval M φ compact ρ (term n w.index t) = eval M φ raw ρ (term n id t) := by
  induction t generalizing ρ with
  | fvar d _ => exact same d scope.1
  | _ => simp_all [term,Scoped]

/-- Every variable in the raw constructor spine belongs to its carried
annotation, including after stripping a wrapper or reusing a parameter. -/
theorem OpensWith.rawMembers {ann Γ p t z vars ds} (op : Opens ann Γ true p t vars ds z)
    {E : ConLeche.Env} (m : EnvModel V E) {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (shared : SharedLocals m.M φ n w σ (vars.take p))
    (raw : Nat → V) (same : ∀ i, w.available i → σ (w.index i) = raw i)
    (fit : FitsS (evalTele m.M φ σ vars.length ConLeche.ρ₀ (term n w.index t))
      (vars.map fun x => raw (localDepth x))) :
    ∀ x ∈ vars, raw (localDepth x) ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term n id (localDomain x)) := by
  induction op generalizing w σ with
  | nil => simp
  | @pi t A X B body z d p xs ds head strip cv typed fresh scope _ inst tail ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · have annotation : FormedAt m.M φ n w σ X := by
        cases p with
        | zero => exact formed.domain.stripped m ag (strip rfl) cv typed
        | succ _ => exact shared.1
      obtain ⟨eq,next⟩ := formed.openBody m ag annotation cv fresh.2 scope.2.2.1 inst
      have hv : raw d ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) := eq ▸ fit.1
      have later : SharedLocals m.M φ n (w.bind d) (setF σ w.depth (raw d)) (xs.take (p-1)) := by
        cases p with
        | zero => trivial
        | succ _ => exact shared.2 _ hv
      have rel (i) (hi : (w.bind d).available i) : setF σ w.depth (raw d) ((w.bind d).index i) = raw i := by
        rcases hi with ⟨old,lt⟩ | rfl
        · simp [World.bind,extend,Nat.ne_of_lt lt,setF,Nat.ne_of_lt (w.below i old),same i old]
        · simp [World.bind,extend,setF]
      have tel := teleOpened (M := m.M) (φ := φ) (σ := σ) inst formed.scope.2 annotation.scope
        (Nat.max_le.mp fresh.2).2 scope.2.2.1 (raw d) xs.length
        (Frame.binder (Or.inr rfl) formed.frame).2.1.fvarsBelow (tail.rawSpine n (w.bind d).index)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | inTail
      · exact readAtWorld w n raw σ same X annotation.scope ConLeche.ρ₀ ▸ hv
      · exact ih (next _ hv) later rel (tel.symm ▸ fit.2) x inTail
    · contradiction

theorem SharedLocals.members {xs : List Expr} {n : Names} {w : World} {σ : Nat → V}
    (locals : SharedLocals M φ n w σ xs) (raw : Nat → V)
    (same : ∀ i, w.available i → σ (w.index i) = raw i)
    (fit : FitsS (parameterTele M φ n w σ xs) (xs.map (fun x => raw (localDepth x)))) :
    ∀ x ∈ xs, raw (localDepth x) ∈ˢ eval M φ raw ConLeche.ρ₀ (term n id (localDomain x)) := by
  induction xs generalizing w σ with
  | nil => simp
  | cons v xs ih =>
    cases v <;> try contradiction
    case fvar d A =>
      have rel (i) (hi : (w.bind d).available i) : setF σ w.depth (raw d) ((w.bind d).index i) = raw i := by
        rcases hi with ⟨old,lt⟩ | rfl
        · simp [World.bind,extend,Nat.ne_of_lt lt,setF,Nat.ne_of_lt (w.below i old),same i old]
        · simp [World.bind,extend,setF]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | later
      · exact readAtWorld w n raw σ same A locals.1.scope ConLeche.ρ₀ ▸ fit.1
      · exact ih (locals.2 _ fit.1) rel fit.2 x later

end VLean.Core.Families

namespace VLean.TermAdmission
open ConLeche.Sem ConLeche.SetTheory ConLeche.SetTheory.Tower ConLeche.SetModel
variable {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}

theorem OpensAs.spine {xs t u} (h : OpensAs xs t u) : (t.stripPis xs.length).isSome = true := by
  induction h with
  | nil => rfl
  | cons _ ih => exact (Option.isSome_map ..).trans (stripPis_isSome_of_inst_fvar _ _ _ ih)

theorem OpensAs.first {xs ys : List ConLeche.Expr} {t u} (h : OpensAs (xs ++ ys) t u) :
    ∃ middle, OpensAs xs t middle := by
  induction xs generalizing t with
  | nil => exact ⟨t,.nil _⟩
  | cons x xs ih =>
    cases h with
    | cons h => obtain ⟨_,tail⟩ := ih h; exact ⟨_,.cons tail⟩

theorem OpensAs.split {xs ys : List ConLeche.Expr} {t u} (h : OpensAs (xs ++ ys) t u) :
    ∃ middle, OpensAs xs t middle ∧ OpensAs ys middle u := by
  induction xs generalizing t with
  | nil => exact ⟨t,.nil _,h⟩
  | cons x xs ih =>
    cases h with
    | cons h => obtain ⟨_,front,back⟩ := ih h; exact ⟨_,.cons front,back⟩

/-- At a valuation assigning the spine's explicit arguments, reading the
closed Pi telescope gives membership in each original annotated domain. -/
theorem OpensAs.members {xs t u} (h : OpensAs xs t u) (σ ρ : Nat → V)
    (fit : FitsS (evalTele M φ σ xs.length ρ t) (xs.map (eval M φ σ ρ))) :
    ∀ d A, ConLeche.Expr.fvar d A ∈ xs → σ d ∈ˢ eval M φ σ ρ A := by
  induction h with
  | nil => simp
  | @cons xs B z A d h ih =>
    intro i X hit
    rcases List.mem_cons.mp hit with eq | later
    · cases eq; exact fit.1
    · apply ih _ i X later
      have strip := stripPis_isSome_of_inst_fvar _ _ _ h.spine
      rw [(evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) (a := .fvar d A) rfl _ B 0 ρ strip).2.1,instE_zero]
      exact fit.2

theorem OpensAs.applyValues {xs t u} (h : OpensAs xs t u) (σ ρ : Nat → V) (v : V)
    (mem : v ∈ˢ eval M φ σ ρ t) (values : ∀ d A, ConLeche.Expr.fvar d A ∈ xs → σ d ∈ˢ eval M φ σ ρ A) :
    appList v (xs.map (eval M φ σ ρ)) ∈ˢ eval M φ σ ρ u := by
  induction h generalizing v with
  | nil => exact mem
  | @cons xs B z A d h ih =>
    apply ih (app v (σ d)) _ (fun i a k => values i a (List.mem_cons_of_mem _ k))
    rw [eval_inst0 (v := .fvar d A) rfl]
    exact app_mem_piV mem (values d A List.mem_cons_self)

theorem OpensAs.fitsValues {xs t u} (h : OpensAs xs t u) (σ ρ : Nat → V)
    (values : ∀ d A, ConLeche.Expr.fvar d A ∈ xs → σ d ∈ˢ eval M φ σ ρ A) :
    FitsS (evalTele M φ σ xs.length ρ t) (xs.map (eval M φ σ ρ)) := by
  induction h with
  | nil => trivial
  | @cons xs B z A d h ih =>
    refine ⟨values d A List.mem_cons_self,?_⟩
    have strip := stripPis_isSome_of_inst_fvar _ _ _ h.spine
    have tail := ih (fun i a k => values i a (List.mem_cons_of_mem _ k))
    rw [(evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) (a := .fvar d A) rfl _ B 0 ρ strip).2.1,instE_zero] at tail
    exact tail

theorem OpensAs.remainingType {xs t u} (h : OpensAs xs t u) (σ ρ : Nat → V)
    (well : WellDenotedTy M φ σ ρ t)
    (values : ∀ d A, ConLeche.Expr.fvar d A ∈ xs →
      WellDenoted M φ σ ρ (.fvar d A) ∧ σ d ∈ˢ eval M φ σ ρ A) :
    WellDenotedTy M φ σ ρ u := by
  induction h with
  | nil => exact well
  | @cons xs B z A d h ih =>
    apply ih _ (fun i a k => values i a (List.mem_cons_of_mem _ k))
    have val := values d A List.mem_cons_self
    have inner := (WD_forallE_hoist well.1).2 _ val.2
    exact ⟨(WD_inst0 (v := .fvar d A) rfl B val.1).mpr inner.1,
      by rw [eval_inst0 (v := .fvar d A) rfl,eval_fvar]; exact inner.2⟩

end VLean.TermAdmission
