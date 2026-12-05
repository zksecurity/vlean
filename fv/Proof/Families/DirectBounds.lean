import Spec.Rules.Families.Direct
import Proof.CoreSoundness.RecursorCertificate
import Proof.Families.EmptyAdmission

set_option autoImplicit false
namespace VLean.Core.Families

private theorem LamPrefix.expressionBounds {ty rhs tail : Expr} {n arity depth : Nat}
    (read : LamPrefix ty rhs n tail) (typeFv : ty.fvb = 0) (typeLv : exprLpb ty ≤ arity)
    (typeBv : ty.lbr ≤ depth)
    (tailFv : tail.fvb = 0) (tailLv : exprLpb tail ≤ arity) (tailBv : tail.lbr ≤ depth + n) :
    rhs.fvb = 0 ∧ exprLpb rhs ≤ arity ∧ rhs.lbr ≤ depth := by
  induction read generalizing depth with
  | lam_prefix_nil =>
    exact ⟨tailFv,tailLv,by simpa using tailBv⟩
  | @lam_prefix_step a b e r k _ ih =>
    obtain ⟨fva,fvb⟩ := Nat.max_eq_zero_iff.mp typeFv
    obtain ⟨la,lb⟩ : exprLpb a ≤ arity ∧ exprLpb b ≤ arity := Nat.max_le.mp typeLv
    obtain ⟨ba,bb⟩ : a.lbr ≤ depth ∧ b.lbr-1 ≤ depth := Nat.max_le.mp typeBv
    have following := ih (depth := depth+1) fvb lb (by omega) tailFv tailLv (by omega)
    exact ⟨by simp [Expr.fvb,fva,following.1],Nat.max_le.mpr ⟨la,following.2.1⟩,
      Nat.max_le.mpr ⟨ba,by have := following.2.2; omega⟩⟩

private theorem minorLevelBound {minor result : Expr} {minors : List Expr} {arity : Nat}
    (mem : minor ∈ minors) (levels : exprLpb (minors.foldr Expr.pi result) ≤ arity) :
    exprLpb minor ≤ arity := by
  induction minors with
  | nil => simp at mem
  | cons a xs ih =>
    have ⟨left,right⟩ : exprLpb a ≤ arity ∧ exprLpb (xs.foldr Expr.pi result) ≤ arity :=
      Nat.max_le.mp levels
    rcases List.mem_cons.mp mem with rfl | later
    · exact left
    · exact ih later right

private theorem shiftLooseBound {e t : Expr} {us : List Level} (shift : LInst e us t) :
    t.lbr = e.lbr := by
  induction shift <;> simp_all [Expr.lbr]

/-- The direct equation needs no additional RHS-closure assumption. Its
lambda prefix comes from the closed recursor and its residual body is a
minor variable, optionally applied to its single field. -/
theorem DirectMember.closedRules {roles ann Γ b m} (direct : DirectMember roles ann Γ b m)
    (closed : Closed (b.numUniverses+b.large.toNat) m.recursor.type) :
    ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs := by
  intro c mem
  obtain ⟨j,hit⟩ := List.getElem?_of_mem mem
  obtain ⟨l,minors,_,_,⟨len,rec,_⟩,rows⟩ := direct.shape
  have jc := (List.getElem?_eq_some_iff.mp hit).1
  have jm : j < minors.length := len.symm ▸ jc
  let minor := minors[j]
  obtain ⟨field,form,eq,prefixRead⟩ := (rows j c minor hit (List.getElem?_eq_getElem jm)).shape
  let arity := b.numUniverses+b.large.toNat
  have levelR : exprLpb (minors.foldr Expr.pi (directResult b m)) ≤ arity := by
    have := closed.2.2
    rw [rec] at this
    exact (Nat.max_le.mp this).2
  have levelMinor : exprLpb minor ≤ arity := minorLevelBound (List.getElem_mem jm) levelR
  have bounds : (directMinorBody m.ctors.length j field).fvb = 0 ∧
      exprLpb (directMinorBody m.ctors.length j field) ≤ arity ∧
      (directMinorBody m.ctors.length j field).lbr ≤ m.ctors.length + 1 := by
    cases form with
    | nullary =>
      exact ⟨rfl,Nat.zero_le _,by simp [directMinorBody,Expr.lbr]; omega⟩
    | field domain shifted _ _ domainClosed _ _ _ _ shift =>
      have scope := Core.Recursive.plainScope shift
      have loose := (shiftLooseBound shift).trans domainClosed.2.1
      have level : exprLpb shifted ≤ arity := by
        rw [eq] at levelMinor
        exact (Nat.max_le.mp levelMinor).1
      exact ⟨by simp [directMinorBody,Expr.fvb,scope],by simp [directMinorBody,exprLpb,level],
        by simp [directMinorBody,Expr.lbr,loose]; omega⟩
  have out := LamPrefix.expressionBounds prefixRead closed.1 closed.2.2 (Nat.le_of_eq closed.2.1)
    bounds.1 bounds.2.1 (by simpa using bounds.2.2)
  exact ⟨out.1,Nat.eq_zero_of_le_zero out.2.2,out.2.1⟩

end VLean.Core.Families
