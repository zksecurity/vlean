import ConLeche.Verify.Knot
import Proof.EndToEnd.Prelude.Structural
import Proof.EndToEnd.Prelude.Twin

/-! A computable approximation of con-leche's specification knot. The knot is
a `partial_fixpoint`, which the kernel cannot evaluate. Here the recursion
runs on fuel, and an optional answer table short-cuts calls whose results
are already proved. Every `.ok` answer is an answer of the real knot. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Prelude
open ConLeche Lean.Order

make_twins whnfCoreBody whnfBody inferBody inferBodyIO defeqBody ensureSort using
  bvarBound_eq fvarRange_eq bvarB_eq fvarB_eq hasFvar_eq instantiate1_eq instantiateList_eq abstract1_eq
  getAppFn_eq nameDecEq_eq levelDecEq_eq exprDecEq_eq findConst_eq wscopedB_eq fvarLeaves_eq leqCore_eq

/-- One round of the knot: every slot runs its body over `r`. -/
noncomputable def step (env : Env) (r : Bool → CoreFns) (eager : Bool) : CoreFns where
  whnfCore c d e := Twin.ConLeche.whnfCoreBody .verified (r eager) env c d e
  whnf d e := Twin.ConLeche.whnfBody (r eager) env d e
  infer d e := Twin.ConLeche.inferBody (r eager) env d e
  defeq d a b := Twin.ConLeche.defeqBody .verified eager (r eager) env d a b
  defeqE d a b := Twin.ConLeche.defeqBody .verified true (r true) env d a b
  inferIO d e := Twin.ConLeche.inferBodyIO (r eager).ioView env d e

/-- `r` only answers what the knot answers. -/
def Below (env : Env) (r : Bool → CoreFns) : Prop :=
  ∀ eager, r eager ⊑ pureFns .verified eager env

theorem step_below {env : Env} {r : Bool → CoreFns} (h : Below env r) :
    Below env (step env r) := by
  intro eager
  have id_mono : monotone (fun x : CoreFns => x) := fun _ _ h => h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a b
  · intro e
    change Twin.ConLeche.whnfCoreBody .verified (r eager) env a b e ⊑ whnfCore .verified eager env b e a
    rw [← Twin.ConLeche.whnfCoreBody.eq, whnfCore_unfold]
    exact whnfCoreBody.record_monotone _ _ _ id_mono _ _ _ _ _ _ (h eager)
  · change Twin.ConLeche.whnfBody (r eager) env a b ⊑ whnf .verified eager env a b
    rw [← Twin.ConLeche.whnfBody.eq, whnf_unfold]
    exact whnfBody.record_monotone _ _ id_mono _ _ _ _ _ (h eager)
  · change Twin.ConLeche.inferBody (r eager) env a b ⊑ inferTypeCore .verified eager env a b
    rw [← Twin.ConLeche.inferBody.eq, inferTypeCore_unfold]
    exact inferBody.record_monotone _ _ id_mono _ _ _ _ _ (h eager)
  · intro e
    change Twin.ConLeche.defeqBody .verified eager (r eager) env a b e ⊑ isDefEqCore .verified eager env a b e
    rw [← Twin.ConLeche.defeqBody.eq, isDefEqCore_unfold]
    exact defeqBody.record_monotone _ _ _ _ id_mono _ _ _ _ _ _ (h eager)
  · intro e
    change Twin.ConLeche.defeqBody .verified true (r true) env a b e ⊑ isDefEqCore .verified true env a b e
    rw [← Twin.ConLeche.defeqBody.eq, isDefEqCore_unfold]
    exact defeqBody.record_monotone _ _ _ _ id_mono _ _ _ _ _ _ (h true)
  · change Twin.ConLeche.inferBodyIO (r eager).ioView env a b ⊑ inferTypeIO .verified eager env a b
    rw [← Twin.ConLeche.inferBodyIO.eq, inferTypeIO_unfold]
    exact inferBodyIO.record_monotone _ _ (CoreFns.monotone_ioView _ id_mono) _ _ _ _ _ (h eager)

/-- No answers. -/
def none : CoreFns where
  whnfCore _ _ _ := CheckM.bot
  whnf _ _ := CheckM.bot
  infer _ _ := CheckM.bot
  defeq _ _ _ := CheckM.bot
  defeqE _ _ _ := CheckM.bot
  inferIO _ _ := CheckM.bot

theorem bot_below {α : Type} (x : CheckM α) : CheckM.bot ⊑ x := FlatOrder.rel.bot

theorem none_below (r : CoreFns) : none ⊑ r :=
  ⟨fun _ _ _ => bot_below _, fun _ _ => bot_below _, fun _ _ => bot_below _,
    fun _ _ _ => bot_below _, fun _ _ _ => bot_below _, fun _ _ => bot_below _⟩

/-- The knot run on fuel. -/
noncomputable def fuelled (env : Env) : Nat → Bool → CoreFns
  | 0 => fun _ => none
  | n + 1 => step env (fuelled env n)

theorem fuelled_below (env : Env) : ∀ n, Below env (fuelled env n)
  | 0 => fun _ => none_below _
  | n + 1 => step_below (fuelled_below env n)

theorem ok_of_below {α : Type} {x y : CheckM α} {a : α} (h : x ⊑ y) (hx : x = .ok a) : y = .ok a := by
  subst hx
  cases h
  rfl

end VLean.EndToEnd.Prelude
