import Proof.Families.NestedWrapperCompare
import Proof.Families.NestedLevelCompare

/-!
# Two terms that beta/zeta-reduce to one rigid type

`isDefEqCore .verified eager env d a b` answers `true` when `a` and `b` both reach a rigid type `T`
(`TRigid`: a closed `∀`, a free-variable spine, an inert family application) by the finite head
steps `HeadSteps` (beta, zeta, and beta under an application spine), and the proof-irrelevance probe
is settled by a positive lookup: one side is not a proof by the head-data reading `notProofFast`
(`T`'s own head sort is `Type`-like for the types this is used on). The walk: the sides differ, the
constructor shortcut never applies (a reducible side has a `λ` or `let` at the head of its spine, and
`T` is not a constructor target), `quickDefEq` has no verdict (a reducible side is an application or a
`let`), proof irrelevance answers `false`, the cheap `whnfCore` takes each side to `T`, and
`quickDefEq T T` is `true`. No unfolding of a constant, no checker verdict as a premise.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedHeadCompare
open ConLeche VLean.FamilySoundness.NestedHeadReduction VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedAliasCompare

/-- A side of a head-step chain either is the end `T`, or is an application or a `let` whose spine
head is not a constant. -/
theorem headSteps_shape {e T : Expr} (h : HeadSteps e T) :
    e = T ∨ (((∃ f x, e = .app f x) ∨ ∃ t v b, e = .letE t v b) ∧
      ¬∃ c us, e.getAppFn = .const c us) := by
  induction h with
  | refl e => exact .inl rfl
  | beta ty body a => exact .inr ⟨.inl ⟨_, _, rfl⟩, by simp [Expr.getAppFn]⟩
  | zeta ty v body => exact .inr ⟨.inr ⟨_, _, _, rfl⟩, by simp [Expr.getAppFn]⟩
  | @app f g step a ih =>
    rcases ih with rfl | ⟨_, hn⟩
    · exact .inl rfl
    · exact .inr ⟨.inl ⟨_, _, rfl⟩, by simpa [Expr.getAppFn] using hn⟩
  | @trans a b c first rest ih1 ih2 =>
    rcases ih1 with rfl | h1
    · exact ih2
    · exact .inr h1

theorem ctorTargetFor_steps {env : Env} {d : Nat} {T : Expr} (eager : Bool) (hT : TRigid env d T)
    {e : Expr} (he : HeadSteps e T) (o : Expr) : ctorTargetFor env eager o e = none := by
  rcases headSteps_shape he with rfl | ⟨_, hn⟩
  · exact ctorTargetFor_T eager hT o
  · unfold ctorTargetFor
    split
    · unfold ctorTarget
      split
      · rfl
      · split
        · rename_i c us hc; exact (hn ⟨c, us, hc⟩).elim
        · rfl
    · rfl

theorem quickDefEq_steps (mode : CheckMode) (r : CoreFns) (d : Nat) {T a b : Expr}
    (ha : HeadSteps a T) (hb : HeadSteps b T) (hab : (a == b) = false) :
    quickDefEq mode r d a b = .ok none := by
  unfold quickDefEq
  rw [if_neg (by simp [hab])]
  rcases headSteps_shape ha with rfl | ⟨ha', _⟩ <;> rcases headSteps_shape hb with rfl | ⟨hb', _⟩
  · simp at hab
  · rcases hb' with ⟨f, x, rfl⟩ | ⟨t, v, c, rfl⟩ <;> cases a <;> simp [pure, Except.pure]
  · rcases ha' with ⟨f, x, rfl⟩ | ⟨t, v, c, rfl⟩ <;> cases b <;> simp [pure, Except.pure]
  · rcases ha' with ⟨f, x, rfl⟩ | ⟨t, v, c, rfl⟩ <;> rcases hb' with ⟨g, y, rfl⟩ | ⟨t', v', c', rfl⟩ <;>
      simp [pure, Except.pure]

section Compare
variable {env : Env} {d : Nat} {T : Expr} (eager : Bool) (hT : TRigid env d T)

include hT in
theorem whnfCore_steps {e : Expr} (he : HeadSteps e T) :
    (pureFns .verified eager env).whnfCore true d e = .ok T := by
  show ConLeche.whnfCore .verified eager env d e true = _
  rw [he.core .verified eager env d true]
  exact hT.whnfCore eager true

include hT in
/-- **Two terms that head-reduce to one rigid type are equal for the verified checker**, at either
eagerness, when proof irrelevance's cheap probe reads one of them as a non-proof. -/
theorem isDefEqCore_headSteps {a b : Expr} (ha : HeadSteps a T) (hb : HeadSteps b T)
    (hnp : (notProofFast env.find? env.findTable? a || notProofFast env.find? env.findTable? b) = true) :
    isDefEqCore .verified eager env d a b = .ok true := by
  by_cases hab : (a == b) = true
  · rw [eq_of_beq hab]; exact VLean.FamilySoundness.NestedLevelCompare.isDefEqCore_refl _ _ _ _ _
  · have hab' : (a == b) = false := by simpa using hab
    rw [isDefEqCore_unfold]
    have h1 := ctorTargetFor_steps eager hT hb a
    have h2 := ctorTargetFor_steps eager hT ha b
    have hq := quickDefEq_steps .verified (pureFns .verified eager env) d ha hb hab'
    have hp : propIrrel (pureFns .verified eager env) env d a b = .ok false := by
      simp [propIrrel, hnp, pure, Except.pure]
    have hwa := whnfCore_steps eager hT ha
    have hwb := whnfCore_steps eager hT hb
    have hTT : quickDefEq .verified (pureFns .verified eager env) d T T = .ok (some true) := by
      unfold quickDefEq; simp [pure, Except.pure]
    unfold defeqBody defeqLazy
    simp [hab', h1, h2, bind, Except.bind, hq, hp, hwa, hwb, hTT, pure, Except.pure]

end Compare

end VLean.FamilySoundness.NestedHeadCompare
