import Proof.AdmissionSoundness.RecursorType
import ConLeche.Kernel.Inductives.BlockShape

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private theorem abstractHead {n : ConLeche.Name} {us : List ConLeche.Level} {e : ConLeche.Expr}
    (h : e.getAppFn = .const n us) (d k : Nat) :
    (e.abstract1 d k).getAppFn = .const n us := by
  induction e <;> try contradiction
  case const => exact h
  case app f a ih _ => exact ih h

-- Closing a preceding variable acts under every Pi before the major. Its
-- domain still has the same constant head at the same universe instance.
private theorem abstractMajor {n : ConLeche.Name} {us : List ConLeche.Level} {i : Nat} {e : ConLeche.Expr}
    {ds : List ConLeche.Expr} {a b : ConLeche.Expr} (peel : e.stripPis i = some (ds,.forallE a b))
    (head : a.getAppFn = .const n us) (d k : Nat) :
    ∃ ds' a' b', (e.abstract1 d k).stripPis i = some (ds',.forallE a' b') ∧
      a'.getAppFn = .const n us := by
  induction i generalizing e ds k with
  | zero =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj peel)
    exact ⟨_,_,_,rfl,abstractHead head d k⟩
  | succ i ih =>
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨xs,t⟩,hp,he⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨_,rfl⟩ := Prod.mk.inj he
      obtain ⟨ys,a',b',step,hh⟩ := ih hp (k+1)
      refine ⟨A.abstract1 d k :: ys,a',b',?_,hh⟩
      simp [ConLeche.Expr.abstract1,ConLeche.Expr.stripPis,step]

private theorem closeMajor (names : Names) (index : Nat → Nat) {member : ConLeche.Name} {us : List ConLeche.Level}
    (xs : List Expr) (vars : ∀ x ∈ xs, ∃ d a, x = .fvar d a) (a b : ConLeche.Expr)
    (head : a.getAppFn = .const member us) :
    ∃ ds a' b', (closePiAt names index xs (.forallE a b)).stripPis xs.length = some (ds,.forallE a' b') ∧
      a'.getAppFn = .const member us := by
  induction xs with
  | nil => exact ⟨_,_,_,rfl,head⟩
  | cons x xs ih =>
    obtain ⟨d,A,rfl⟩ := vars x List.mem_cons_self
    obtain ⟨ds,a',b',tel,hh⟩ := ih (fun y hy => vars _ (List.mem_cons_of_mem _ hy))
    obtain ⟨ys,dom,rest,step,hh'⟩ := abstractMajor tel hh (index d) 0
    refine ⟨term names index A :: ys,dom,rest,?_,hh'⟩
    simpa [closePiAt,ConLeche.Expr.stripPis] using congrArg (Option.map fun (p : List ConLeche.Expr × ConLeche.Expr) =>
      (term names index A :: p.1,p.2)) step

theorem publishedRecursorMajor {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {pubs : List Publication} (row : Admission s j pubs) {f : FamilyContext}
    (published : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs)
    (names : Names) :
    let ty := term names id (s.term (s.slot f.recursor).ty)
    let mI := (s.terms f.pre).length + f.indexCount.val
    ∃ ds a b, ty.stripPis mI = some (ds,.forallE a b) ∧
      a.getAppFn = .const (names.constant f.ind.val) ((s.universes f.shifted).map (level names)) ∧
      ConLeche.recTargetOf [names.constant f.ind.val] mI ty = 0 := by
  obtain ⟨indices,_,d,A,_,_,len,rfl,_,domain,ty,_,_,_,vars,ind,_⟩ :=
    familyRecursorType v decode row published names id Function.injective_id
  rw [ind] at domain
  have head : (term names id A).getAppFn = .const (names.constant f.ind.val)
      ((s.universes f.shifted).map (level names)) := by
    rw [domain,ConLeche.Expr.getAppFn_mkAppN]; rfl
  rw [closePiAt,List.foldr_append] at ty
  let body := (ConLeche.Expr.mkAppN (term names id (s.term f.motive))
    ((indices ++ [VLean.Expr.fvar d A]).map (term names id))).abstract1 d 0
  change _ = closePiAt names id (s.terms f.pre ++ indices) (.forallE (term names id A) body) at ty
  obtain ⟨ds,a,b,peel,hh⟩ := closeMajor names id (s.terms f.pre ++ indices) vars _ body head
  rw [List.length_append,len] at peel
  rw [← ty] at peel
  exact ⟨ds,a,b,peel,hh,by simp [ConLeche.recTargetOf,peel,hh]⟩

end VLean.AdmissionSoundness
