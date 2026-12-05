import Proof.Families.DirectRuleBody

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem LamPrefix.resolves {t rhs body : Expr} {k : Nat}
    (shape : LamPrefix t rhs k body) (n : Names) (E : ConLeche.Env)
    (typeRef : (term n id t).constsResolve E = true)
    (bodyRef : (term n id body).constsResolve E = true) :
    (term n id rhs).constsResolve E = true := by
  induction shape with
  | lam_prefix_nil => exact bodyRef
  | lam_prefix_step a b e r k prev ih =>
    have ⟨dom,rest⟩ := Bool.and_eq_true_iff.mp typeRef
    exact Bool.and_eq_true_iff.mpr ⟨dom,ih rest bodyRef⟩

private theorem foldedRefs (n : Names) (E : ConLeche.Env) (ds : List Expr) (e : Expr)
    (ok : (term n id (ds.foldr Expr.pi e)).constsResolve E = true) :
    ∀ a ∈ ds, (term n id a).constsResolve E = true := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro d mem
    exact (List.mem_cons.mp mem).elim (· ▸ head) (ih tail d)

theorem DirectMember.ruleReferences {roles ann Γ b member}
    (h : DirectMember roles ann Γ b member) (n : Names) (E : ConLeche.Env)
    (typeRef : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (j : Fin member.ctors.length) :
    (blockRule b n member.ctors[j]).rhs.constsResolve E = true := by
  obtain ⟨l,minors,_,_,⟨len,rec,_⟩,ctors⟩ := h.shape
  have valid : j.val < minors.length := by rw [len]; exact j.isLt
  let c := member.ctors[j]
  let a := minors[j]
  let ns := declarationNames n b.recFormals
  obtain ⟨field,form,eq,prefixRead⟩ := (ctors j c a (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem valid)).shape
  apply LamPrefix.resolves prefixRead ns E typeRef
  change (term ns id member.recursor.type).constsResolve E = true at typeRef
  rw [rec] at typeRef
  have aRef := foldedRefs ns E minors _ (Bool.and_eq_true_iff.mp typeRef).2 a (List.getElem_mem valid)
  cases form with
  | nullary => rfl
  | field domain shifted _ _ _ _ _ _ _ _ =>
    rw [eq] at aRef
    have X := (Bool.and_eq_true_iff.mp aRef).1
    exact Bool.and_eq_true_iff.mpr ⟨X,rfl⟩

private theorem LamPrefix.spine {t e body : Expr} {k : Nat}
    (read : LamPrefix t e k body) (n : Names) {q : Nat}
    (endRead : ((term n id body).stripLams q).isSome = true) :
    ((term n id e).stripLams (k+q)).isSome = true := by
  induction read with
  | lam_prefix_nil => simpa only [Nat.zero_add] using endRead
  | lam_prefix_step a b e r k prev ih =>
    rw [show k+1+q = k+q+1 by omega]
    exact (Option.isSome_map ..).trans (ih endRead)

theorem DirectMember.ruleSyntax {roles ann Γ b member}
    (h : DirectMember roles ann Γ b member) (n : Names) (E : ConLeche.Env)
    (typeRef : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (j : Fin member.ctors.length) :
    let rl := blockRule b n member.ctors[j]
    rl.rhs.constsResolve E = true ∧ (rl.rhs.stripLams (b.recPrefix+rl.nfields)).isSome = true := by
  have presize : b.recPrefix = member.ctors.length+1 := by
    simp [Block.recPrefix,h.single,h.noParams,Block.constructors,List.zipIdx,Nat.add_comm]
  refine ⟨h.ruleReferences n E typeRef j,?_⟩
  obtain ⟨l,minors,_,_,⟨len,_,_⟩,ctors⟩ := h.shape
  have valid : j.val < minors.length := by rw [len]; exact j.isLt
  obtain ⟨field,form,_,lams⟩ := (ctors j member.ctors[j] minors[j]
    (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem valid)).shape
  rw [presize]
  apply LamPrefix.spine lams (declarationNames n b.recFormals)
  change ((term (declarationNames n b.recFormals) id (directMinorBody member.ctors.length j field)).stripLams
    member.ctors[j].numFields).isSome = true
  cases form with
  | nullary count _ => rw [count]; rfl
  | field _ _ count _ _ _ _ _ _ _ => rw [count]; rfl

variable {V : Type _} [ConLeche.SetTheory V]

/-- At fitting prefix and field values, the direct stored RHS computes the
appropriate minor. The RHS is also graded with no application arguments. -/
theorem DirectMember.ruleComputation {roles ann Γ b member}
    (h : DirectMember roles ann Γ b member) (n : Names) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (j : Fin member.ctors.length)
    (formed : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type) :
    let rhs := (blockRule b n member.ctors[j]).rhs
    WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ rhs ∧
    ∀ xs fs, FitsS (teleS M φ b.recPrefix (member.recursor.translate n b.recFormals).type) xs →
      FitsS (teleS M φ member.ctors[j].numFields
        (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) fs →
      appList (evalS M φ rhs) (xs ++ fs) = appList (xs.getD (j+1) empty) fs ∧ SpineOk (evalS M φ rhs) (xs ++ fs) := by
  obtain ⟨l,minors,_,_,⟨len,rec,_⟩,ctors⟩ := h.shape
  have valid : j.val < minors.length := by rw [len]; exact j.isLt
  let c := member.ctors[j]
  let a := minors[j]
  let ns := declarationNames n b.recFormals
  obtain ⟨field,form,eq,prefixRead⟩ := (ctors j c a (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem valid)).shape
  have presize : b.recPrefix = member.ctors.length + 1 := by
    simp [Block.recPrefix,h.single,h.noParams,Block.constructors,List.zipIdx,Nat.add_comm]
  have supply (xs) (fit : FitsS (teleS M φ (member.ctors.length+1) (term ns id member.recursor.type)) xs) :=
    form.ruleBody n M φ xs j.isLt fit.length_eq
      (eq ▸ directMinorRead ns M φ ConLeche.σ₀ rec xs ConLeche.ρ₀ formed
        (by rw [len]; exact fit) (List.getElem?_eq_getElem valid))
  refine ⟨LamPrefix.denoted ns M φ ConLeche.σ₀ prefixRead ConLeche.ρ₀ formed (fun xs hf => (supply xs hf).1),?_⟩
  intro xs fs fit fields
  rw [presize] at fit
  obtain ⟨evalBody,spine⟩ := LamPrefix.beta ns M φ ConLeche.σ₀ prefixRead ConLeche.ρ₀ xs formed fit
  obtain ⟨evalMinor,remaining⟩ := (supply xs fit).2 fs fields
  change appList (evalS M φ (term ns id c.rhs)) (xs ++ fs) = _ ∧ _
  rw [appList_append,evalBody]
  refine ⟨evalMinor,?_⟩
  change SpineOk (eval M φ ConLeche.σ₀ ConLeche.ρ₀ (term ns id c.rhs)) (xs ++ fs)
  rw [SpineOk_append,evalBody]
  exact ⟨spine,remaining⟩

end VLean.Core.Families
