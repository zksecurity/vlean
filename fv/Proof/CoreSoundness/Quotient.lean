import Proof.CoreSoundness.ErasedRows
import Spec.Rules.QuotientRows
import Proof.CoreSoundness.Recursor
import Proof.CoreSoundness.TypingKit
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Env.BasisPinned
set_option autoImplicit false
namespace VLean.CoreSoundness.QuotientProof
open VLean.Core ConLeche.Sem ConLeche.Model ConLeche.Model.Rules ConLeche.SetTheory

theorem argument {d : Nat} {n : Names} {r : Nat → Nat} {e h x : Expr} {xs : List Expr}
    (sp : Spine e h xs) (frame : Frame d (term n r e)) (mem : x ∈ xs) :
    Frame d (term n r x) ∧ LeavesSub (term n r x) (term n r e) := by
  apply Frame.spine frame
  rw [(spineAgreement n r _ _ _ sp).2]
  exact List.mem_map.mpr ⟨_,mem,rfl⟩

theorem foldPoint {V : Type _} [ConLeche.SetTheory V] (f : ConLeche.Expr → V) (xs : List ConLeche.Expr) :
    xs.foldl (fun v x => app v (f x)) pt = pt := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simpa [app_pt] using ih

theorem indSound {V : Type _} [ConLeche.SetTheory V] {src : Environment} {n : Names} {env : ConLeche.Env}
    (m : EnvModel V env) (φ : ConLeche.Name → Nat) (ag : EnvironmentAgreement src n env)
    (qa : QuotientIndAgreement src n) (r : Nat → Nat) (d : Nat) {e out : Expr}
    (h : QuotientRows.Reduction src (Red src) (DefEq src) .ind e out) :
    RedSem m.M φ d (term n r e) (term n r out) := by
  cases h with
  | red_quot_ind w =>
    have fire : QuotientRows.Fire (Red src) w w.first 4 e out := by assumption
    have recHead : QuotientRows.Head src w.elim w.recProvider .ind := by assumption
    have arity : w.first.length = 1 := by assumption
    obtain ⟨head,_,args,fn,step,ctor,_,x,rfl⟩ := fire
    obtain ⟨kind,address,type⟩ := recHead
    have pin := qa.indLookup _ _ kind address type
    obtain ⟨ci,found,len,_⟩ := ag.typeLookup _ _ _ _ type
    rw [pin] at found
    have trans := spineAgreement n r _ _ _ head
    intro fe
    have fmem := List.mem_of_getElem? (lookupExpr fn)
    have ff := argument head fe (show w.fn ∈ w.args by rw [args]; simp [fmem])
    have fm := argument head fe (show w.major ∈ w.args by rw [args]; simp)
    have stepSem : RedSem m.M φ d (term n r w.major) (term n r w.constructorApp) := by
      rcases step with same | deriv
      · rw [same]; exact Red.refl_sound
      · exact redSound m ag _ _ deriv
    obtain ⟨fmk,sub,_⟩ := stepSem fm.1
    have fx := argument ctor fmk (List.mem_of_getElem? (lookupExpr x))
    have xt : LeavesSub (term n r w.x) (term n r e) := LeavesSub.trans fx.2 (LeavesSub.trans sub fm.2)
    have tail (y : ConLeche.Expr) (mem : y ∈ w.tail.map (term n r)) :
        Frame d y ∧ LeavesSub y (term n r e) := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
      exact argument head fe (show z ∈ w.args by rw [args]; simp [hz])
    rw [RecursorProof.translateApps]
    change Frame d (ConLeche.Expr.mkAppN (.app (term n r w.fn) (term n r w.x)) _) ∧ _
    have argFrame := Frame.mkAppN ff.1 (as := [term n r w.x]) (by simpa using fx.1)
    refine ⟨Frame.mkAppN argFrame (fun y hy => (tail y hy).1), ?_, ?_⟩
    · intro l hl
      rcases ConLeche.fvarLeaves_mkAppN hl with first | ⟨y,hy,leaf⟩
      · change l ∈ (ConLeche.Expr.app (term n r w.fn) (term n r w.x)).fvarLeaves at first
        rw [ConLeche.Expr.fvarLeaves] at first
        exact (List.mem_append.mp first).elim (ff.2 l) (xt l)
      · exact (tail y hy).2 l leaf
    · intro σ _ _ nonpoint
      exfalso
      apply nonpoint
      have form := (ConLeche.Expr.mkAppN_getApp (term n r e)).symm
      rw [trans.1,trans.2] at form
      rw [form,eval_mkAppN]
      simp only [term,eval_const,pin]
      have size : ((w.first.map (level n)).map (fun l => l.eval φ)).length = ci.toConstantVal.levelParams.length := by
        simpa [len] using arity
      rw [m.laws.basis_pinned.val found (by decide) size (show pinnedVal ConLeche.quotIndName _ = some (pt : V) by rfl)]
      exact foldPoint _ _

end VLean.CoreSoundness.QuotientProof
