import Proof.AdmissionSoundness.FamilyRules
import ConLeche.Model.Inductives.BlockEvalKit
import ConLeche.Verify.Inductives.ClassMatchRun

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.CoreSoundness
open ConLeche (ClassGen ClassCtor Name ErasedEqs)
open ConLeche.Model

private theorem absErased {e f : ConLeche.Expr} (h : e.ErasedEq f) (d k : Nat) :
    (e.abstract1 d k).ErasedEq (f.abstract1 d k) := by
  induction e generalizing f k <;> cases f <;> simp_all [ConLeche.Expr.ErasedEq,ConLeche.Expr.abstract1]
  split <;> rfl

private theorem closeErased {as bs : List ConLeche.Expr} (doms : ErasedEqs as bs)
    {e f : ConLeche.Expr} (body : e.ErasedEq f) (d : Nat) :
    (ConLeche.closeLams as d e).ErasedEq (ConLeche.closeLams bs d f) := by
  induction as generalizing bs d with
  | nil => cases bs <;> first | exact body | exact doms.elim
  | cons a xs ih =>
    cases bs with
    | nil => exact doms.elim
    | cons b ys => exact ⟨doms.1,absErased (ih doms.2 (d+1)) d 0⟩

private theorem noHyps {α β} {xs : List α} (f : α → Option (Option β))
    (h : ∀ i ∈ xs, f i = some none) : xs.filterMapM f = some [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.filterMapM_cons,h _ List.mem_cons_self,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

-- For an ordinary constructor the generator's recursive-call loop is empty.
-- The minor lookup and field opening determine its entire generated expression.
theorem generatedPlainRule (g : ClassGen) (recOf : Nat → Option Name) (rlvls : List ConLeche.Level)
    (c : Nat) (x : ClassCtor) (minor : Nat) (desc : ConLeche.ClassSlot)
    (selected : ((List.range g.slots.length).zip g.slots).find? (fun item =>
      match item.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) = some (minor,desc))
    {fvs ws : List ConLeche.Expr} {rest : ConLeche.Expr}
    (opened : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs,rest))
    (normalized : ConLeche.targetPiDomsWith fvs x.tyN = some ws)
    (ordinary : ∀ i, i < x.nF → x.kinds.getD i .ordinary = .ordinary) :
    ConLeche.classGenRule g recOf rlvls c x = some (ConLeche.closeLams (g.pre ++ fvs.map g.binder) 0
      (ConLeche.Expr.mkAppN (g.slotVar minor) fvs)) := by
  simp only [ConLeche.classGenRule,opened,normalized,bind,Option.bind]
  generalize he : (List.range x.nF).filterMapM (m := Option) (β := ConLeche.Expr) _ = res
  have none : res = some [] := by
    rw [← he]
    apply noHyps
    intro i hi
    rw [ordinary i (List.mem_range.mp hi)]
  rw [none]; simp
  generalize hs : ((List.range g.slots.length).zip g.slots).find? _ = pair
  have eq : pair = some (minor,desc) := by
    rw [← hs,← selected]
    congr 1
  rw [eq]

-- Con-leche puts dummy annotations on its minor and other local variables.
-- Closing the same consecutive binder IDs makes the two stored lambda terms
-- agree up to those annotations; at a closed RHS this is syntactic equality.
theorem plainRuleAgreement (n : Names) (index : Nat → Nat) (binders : List VLean.Expr)
    (fields : List VLean.Expr) (minor rhs : VLean.Expr)
    (circuit : term n index rhs = closeAt n index binders
      (ConLeche.Expr.mkAppN (term n index minor) (fields.map (term n index))))
    (body : ConLeche.Expr) (genBinders : List ConLeche.Expr)
    (genMinor : ConLeche.Expr) (genFields : List ConLeche.Expr)
    (generated : body = ConLeche.closeLams genBinders 0 (ConLeche.Expr.mkAppN genMinor genFields))
    (ds : List ConLeche.Expr) (len : binders.length = ds.length)
    (layout : ∀ i x, binders[i]? = some x → ∃ d a, x = .fvar d a ∧ index d = 0+i ∧
      ds[i]? = some (term n index a))
    (dsEq : ErasedEqs ds genBinders) (minorEq : (term n index minor).ErasedEq genMinor)
    (fieldCount : fields.length = genFields.length)
    (fieldEq : ∀ (i : Nat) (a b : ConLeche.Expr), (fields.map (term n index))[i]? = some a → genFields[i]? = some b →
      a.ErasedEq b) : (term n index rhs).ErasedEq body := by
  rw [circuit,closeAt_generated n index binders ds 0 _ len layout,generated]
  exact closeErased dsEq (erasedEq_mkAppN minorEq (by simpa using fieldCount) fieldEq) _

theorem equalClosedRule {a b : ConLeche.Expr} (closed : a.hasFvar = false) (same : a.ErasedEq b) :
    a = b := by
  induction a generalizing b <;> cases b <;> simp_all [ConLeche.Expr.hasFvar,ConLeche.Expr.ErasedEq] <;> grind

end VLean.AdmissionSoundness
