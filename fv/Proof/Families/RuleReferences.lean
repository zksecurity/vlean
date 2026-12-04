import Proof.Families.StoredEquation

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

theorem OpensAs.references {xs t u E} (op : OpensAs xs t u) (refs : t.constsResolve E = true) :
    ∀ x ∈ xs, x.constsResolve E = true := by
  induction op with
  | nil => simp
  | @cons xs B u A d _ ih =>
    obtain ⟨ra,rb⟩ := Bool.and_eq_true_iff.mp refs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | inTail
    · exact ra
    · exact ih (ConLeche.Expr.constsResolve_instantiate1 ra 0 rb) x inTail

private theorem closeReferences {E : ConLeche.Env} (e : ConLeche.Expr) (v : ConLeche.Expr) (k : Nat)
    (refs : (e.instantiate1 v k).constsResolve E = true) : e.constsResolve E = true := by
  induction e generalizing k <;> simp_all [ConLeche.Expr.constsResolve,ConLeche.Expr.instantiate1] <;> grind

theorem OpensLambdas.references {xs t u E} (op : OpensLambdas xs t u) (result : u.constsResolve E = true)
    (vars : ∀ x ∈ xs, x.constsResolve E = true) : t.constsResolve E = true := by
  induction op with
  | nil => exact result
  | @cons xs B u A d _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨vars (.fvar d A) List.mem_cons_self,closeReferences B (.fvar d A) 0
      (ih result (fun x hx => vars x (List.mem_cons_of_mem _ hx)))⟩

private theorem lamSpineBeforeOpen {d : Nat} {ty : ConLeche.Expr} (count : Nat) (e : ConLeche.Expr) (k : Nat)
    (read : ((e.instantiate1 (.fvar d ty) k).stripLams count).isSome = true) :
    (e.stripLams count).isSome = true := by
  induction count generalizing e k with
  | zero => rfl
  | succ count ih =>
    cases e <;> try contradiction
    case bvar i =>
      simp only [ConLeche.Expr.instantiate1] at read
      repeat' split at read
      all_goals contradiction
    case lam a b =>
      exact (Option.isSome_map ..).trans (ih b (k+1) ((Option.isSome_map ..).symm.trans read))

theorem OpensLambdas.spine {xs t u} (op : OpensLambdas xs t u) : (t.stripLams xs.length).isSome = true := by
  induction op with
  | nil => rfl
  | cons _ ih => exact (Option.isSome_map ..).trans (lamSpineBeforeOpen _ _ _ ih)

end VLean.AdmissionSoundness

namespace VLean.Core.Families
open CoreSoundness VLean.AdmissionSoundness

private theorem applicationResolves {E : ConLeche.Env} (args : List ConLeche.Expr) (head : ConLeche.Expr)
    (fn : head.constsResolve E = true) (fields : ∀ x ∈ args, x.constsResolve E = true) :
    (ConLeche.Expr.mkAppN head args).constsResolve E = true := by
  induction args generalizing head with
  | nil => exact fn
  | cons x xs ih =>
    exact ih (.app head x) (Bool.and_eq_true_iff.mpr ⟨fn,fields _ List.mem_cons_self⟩)
      (fun a ha => fields a (List.mem_cons_of_mem _ ha))

theorem Equation.syntax {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} {j} (eq : Equation r roles j) (h : r.Checked roles) (single : b.members = [member])
    (n : Names) {E : ConLeche.Env} (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true) :
    let rhs := term (declarationNames n b.recFormals) id member.ctors[j].rhs
    rhs.constsResolve E = true ∧ (rhs.stripLams (b.recPrefix + member.ctors[j].numFields)).isSome = true := by
  intro rhs
  let ns := declarationNames n b.recFormals
  have lam := openRuleBinders eq.rhsClose ns
  have len := lam.spine
  rw [List.length_map,List.length_append,eq.count,h.prefixLength single] at len
  refine ⟨?_,len⟩
  have piR := reopenBinders (fun _ _ _ _ _ => id) h.close ns id
  rw [List.map_append] at piR
  obtain ⟨_,pre⟩ := piR.first
  have all := pre.references refs
  have minor : (term ns id eq.minorType).constsResolve E = true := all (term ns id (.fvar eq.depth eq.minorType)) (List.mem_map_of_mem (f := term ns id) eq.inPrefix)
  have fields := (reopenBinders (fun _ _ _ _ _ => id) eq.minorClose ns id).references minor
  apply lam.references
  · unfold apps; rw [RecursorProof.translateApps]
    apply applicationResolves
    · exact minor
    · exact fields
  · rw [List.map_append]; intro x hx; exact (List.mem_append.mp hx).elim (all x) (fields x)

end VLean.Core.Families
