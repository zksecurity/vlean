import Proof.Families.RecursiveArgumentClosing
import Proof.Families.BinderValues

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Read a selected field view at its original local depths. The
semantic equation is required only at formed, fitting valuations. -/
theorem OpensWith.rawActualValue {ann Γ mode t cursor terminal args domains}
    (opening : Opens ann Γ mode 0 t args domains cursor) (reduce : Reduces Γ cursor terminal)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ t)
    (source : Nat → V) (same : ∀ i, w.available i → σ (w.index i) = source i) :
    eval m.M φ source ConLeche.ρ₀ (term n id t) =
      openedPiValue n id m.M φ ConLeche.ρ₀ source args domains terminal := by
  generalize hs : 0 = shared at opening
  induction opening generalizing w σ source with
  | nil =>
    let r : Reindexing := ⟨w.available,w.index,w.depth,w.below,w.ordered⟩
    obtain ⟨_,_,_,eq⟩ := reduce.readType (r := r) m ag formed.scope formed.frame formed.leaves formed.type
    have after := formed.reduce m ag reduce
    exact (readAtWorld w n source σ same _ formed.scope ConLeche.ρ₀).symm.trans
      (eq.trans (readAtWorld w n source σ same _ after.scope ConLeche.ρ₀))
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    subst shared
    have red : Reduces Γ t (.pi A B) := head.imp_right And.right
    let r : Reindexing := ⟨w.available,w.index,w.depth,w.below,w.ordered⟩
    obtain ⟨_,_,_,eq⟩ := red.readType (r := r) m ag formed.scope formed.frame formed.leaves formed.type
    have pi := formed.reduce m ag red
    have annotation := pi.domain.stripped m ag (strip rfl) cv typed
    obtain ⟨domainEq,next⟩ := pi.openBody m ag annotation cv fresh.2 scope.2.2.1 inst
    have rawEq := (readAtWorld w n source σ same t formed.scope ConLeche.ρ₀).symm.trans
      (eq.trans (readAtWorld w n source σ same (.pi A B) pi.scope ConLeche.ρ₀))
    rw [rawEq]
    change piV (eval m.M φ source ConLeche.ρ₀ (term n id A)) _ = piV _ _
    apply piV_congr
    intro value fit
    have carried : value ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) := by
      rw [← domainEq,readAtWorld w n source σ same A pi.scope.1 ConLeche.ρ₀]
      exact fit
    have bodyFormed := next value carried
    let source' := setF source d value
    let compact' := setF σ w.depth value
    have same' : ∀ i, (w.bind d).available i → compact' ((w.bind d).index i) = source' i := by
      intro i hi
      rcases hi with ⟨old,lt⟩ | rfl
      · simp [compact',source',World.bind,extend,Nat.ne_of_lt lt,setF,
          Nat.ne_of_lt (w.below i old),same i old]
      · simp [compact',source',World.bind,extend,setF]
    have bodySyntax := (openAt w n inst pi.scope.2 annotation.scope
      (Nat.max_le.mp fresh.2).2 scope.2.2.1).1
    have opened : eval m.M φ compact' ConLeche.ρ₀ (term n (w.bind d).index body) =
        eval m.M φ σ (ConLeche.push value ConLeche.ρ₀) (term n w.index B) := by
      rw [bodySyntax]
      exact eval_open (M := m.M) (φ := φ) (σ := σ)
        (Frame.binder (Or.inr rfl) pi.frame).2.1.fvarsBelow value ConLeche.ρ₀
    have rawBody := (readAtWorld (w.bind d) n source' compact' same' body bodyFormed.scope ConLeche.ρ₀).symm.trans
      (opened.trans (readAtWorld w n source σ same B pi.scope.2 (ConLeche.push value ConLeche.ρ₀)))
    rw [← rawBody]
    exact ih reduce bodyFormed source' same' rfl

/-- Reindexing free locals is composition of the valuation. This law
needs no condition on carried annotations. -/
theorem termReindexValue {V : Type _} [ConLeche.SetTheory V]
    (n : Names) (idx : Nat → Nat) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (σ : Nat → V) (e : Expr) (ρ : Nat → V) :
    eval M φ σ ρ (term n idx e) =
      eval M φ (fun d => σ (idx d)) ρ (term n id e) := by
  induction e generalizing ρ with
  | fvar => rfl
  | _ => simp_all [term]

/-- At every formed valuation the raw field type equals the selected
walked Pi spine. The equation uses the actual argument domains and the
recorded reduct; it makes no claim about valuations that do not fit. -/
theorem RecursiveFieldView.walkedValue {ann Γ b member params depth domain terminal args domains cursor}
    (view : RecursiveFieldView ann Γ b member params depth domain terminal args domains cursor)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env) {φ : ConLeche.Name → Nat}
    {w : World} {σ : Nat → V} (formed : FormedAt m.M φ n w σ domain) :
    eval m.M φ σ ConLeche.ρ₀ (term n w.index domain) =
      eval m.M φ σ ConLeche.ρ₀ (term n w.index (closeArguments args domains terminal)) := by
  let source := fun d => σ (w.index d)
  have raw := view.opens.rawActualValue view.reduces m ag formed source (fun _ _ => rfl)
  obtain ⟨inputs,scope,frame⟩ := view.opens.actualDomainFrames m ag w formed.scope formed.frame
  let after := openedWorld w args
  have terminalFrame : Frame after.depth (term n after.index terminal) := by
    rcases view.reduces with rfl | red
    · exact frame
    · let r : Reindexing := ⟨after.available,after.index,after.depth,after.below,after.ordered⟩
      exact ((soundness V Γ.1 Γ.2 n env m (fun _ => 0) ag r).1 _ _ red scope frame).1
  have terminalLoose : terminal.lbr = 0 := by
    have bound := ConLeche.Expr.looseBVarsBounded_iff.mp terminalFrame.2.1
    rw [boundedTerm] at bound
    omega
  have closed := closeArgumentsValue n id Function.injective_id m.M φ ConLeche.ρ₀
    args domains terminal inputs terminalLoose source
  calc
    eval m.M φ σ ConLeche.ρ₀ (term n w.index domain) =
        eval m.M φ source ConLeche.ρ₀ (term n id domain) := termReindexValue n w.index m.M φ σ domain _
    _ = openedPiValue n id m.M φ ConLeche.ρ₀ source args domains terminal := raw
    _ = eval m.M φ source ConLeche.ρ₀ (term n id (closeArguments args domains terminal)) := closed.symm
    _ = eval m.M φ σ ConLeche.ρ₀ (term n w.index (closeArguments args domains terminal)) :=
      (termReindexValue n w.index m.M φ σ (closeArguments args domains terminal) _).symm

/-- Closing a selected view leaves only the locals available before its
argument telescope. Dependencies inside carried annotations are ignored
by the same term-level test used for separation. -/
theorem OpensWith.walkedAvailable {ann Γ mode t cursor terminal args domains}
    (opening : Opens ann Γ mode 0 t args domains cursor) (reduce : Reduces Γ cursor terminal)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    {n : Names} (ag : CoreSoundness.Agreements Γ.1 Γ.2 n env)
    (w : World) (scope : Scoped w.available t) :
    ∀ q, usesLocal q (closeArguments args domains terminal) = true → w.available q := by
  have redScoped {a b : Expr} (red : Reduces Γ a b) (P : Nat → Prop) (source : Scoped P a) : Scoped P b := by
    rcases red with rfl | step
    · exact source
    · exact (Core.Recursive.fullSound (φ := fun _ => 0) m ag.environment ag.projection
        ag.projectionBodies ag.structureEta ag.recursor ag.recursorDomain ag.recursorK
        ag.quotientLift ag.quotientInd step).scope P source
  generalize hs : 0 = shared at opening
  induction opening generalizing w with
  | nil => exact fun q h => Scoped.localUse (redScoped reduce w.available scope) h
  | @pi t A X B body z d shared xs ds head strip cv typed fresh variableScope closed inst tail ih =>
    subst shared
    have piScope := redScoped (head.imp_right And.right) w.available scope
    have annotationScope := (strip rfl).subexpression (Scoped w.available)
      (fun _ _ h => h.1) (fun _ _ h => h.2) piScope.1
    have bodyScope := (openAt w n inst piScope.2 annotationScope (Nat.max_le.mp fresh.2).2
      variableScope.2.2.1).2
    intro q used
    change usesLocal q A || usesLocal q (abstractLocal d 0 (closeArguments xs ds terminal)) = true at used
    simp only [Bool.or_eq_true] at used
    rcases used with argument | tailUse
    · exact Scoped.localUse piScope.1 argument
    · obtain ⟨different,used⟩ := (abstractLocalUses q d 0 _).mp tailUse
      rcases ih reduce (w.bind d) bodyScope rfl q used with ⟨old,_⟩ | hit
      · exact old
      · exact False.elim (different hit)

end VLean.Core.Families
