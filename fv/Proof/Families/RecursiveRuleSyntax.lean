import Proof.Families.RecursiveBranchData
import Proof.Families.RecursiveShape
import Proof.Families.RuleReferences

set_option autoImplicit false
namespace VLean.TermAdmission
open VLean.Core VLean.CoreSoundness

/-- The opened result uses only declarations already read by its Pi
and the annotations of the variables used to open that Pi. -/
theorem OpensAs.resultReferences {xs t u E} (op : OpensAs xs t u)
    (refs : t.constsResolve E = true) : u.constsResolve E = true := by
  induction op with
  | nil => exact refs
  | @cons xs B u A d _ ih =>
    obtain ⟨domain,body⟩ := Bool.and_eq_true_iff.mp refs
    exact ih (ConLeche.Expr.constsResolve_instantiate1 domain 0 body)

end VLean.TermAdmission
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

private theorem applicationParts {E : ConLeche.Env} (head : ConLeche.Expr) (args : List ConLeche.Expr)
    (refs : (head.mkAppN args).constsResolve E = true) :
    head.constsResolve E = true ∧ ∀ x ∈ args, x.constsResolve E = true := by
  induction args generalizing head with
  | nil => exact ⟨refs,by simp⟩
  | cons a args ih =>
    obtain ⟨first,tail⟩ := ih (.app head a) refs
    obtain ⟨fn,arg⟩ := Bool.and_eq_true_iff.mp first
    exact ⟨fn,fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ arg) (tail x)⟩

/-- Every recursive call's references follow from its checked hypothesis
and the recursor application used for the call. -/
theorem RecursiveCallInfo.references {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    (ns : Names) {E : ConLeche.Env}
    (hyp : (term ns id info.hypothesisType).constsResolve E = true)
    (recRefs : (term ns id recApplied).constsResolve E = true) :
    (term ns id info.call).constsResolve E = true := by
  have pi := reopenBinders (fun _ _ _ _ _ => id) info.hypothesisShape ns id
  have body := pi.resultReferences hyp
  change ((term ns id (apps motive info.indices)).constsResolve E &&
    (term ns id (apps info.field info.arguments)).constsResolve E) = true at body
  obtain ⟨indices,field⟩ := Bool.and_eq_true_iff.mp body
  rw [apps,RecursorProof.translateApps] at indices
  have parts := applicationParts _ _ indices
  apply (openRuleBinders info.callShape ns).references
  · change ((term ns id (apps recApplied info.indices)).constsResolve E &&
      (term ns id (apps info.field info.arguments)).constsResolve E) = true
    refine Bool.and_eq_true_iff.mpr ⟨?_,field⟩
    rw [apps,RecursorProof.translateApps]
    exact applicationResolves _ _ recRefs parts.2
  · exact pi.references hyp

/-- The published equation is a closed lambda spine with references
available in the recursor's environment, including its own constant. -/
theorem RecursiveBranchReadout.equationSyntax {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {n : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o n j) (single : b.members = [member]) {E : ConLeche.Env}
    (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (self : (E.find? (n.constant member.recursor.index)).isSome = true) :
    let rhs := (blockRule b n member.ctors[j]).rhs
    rhs.constsResolve E = true ∧ (rhs.stripLams (b.recPrefix + member.ctors[j].numFields)).isSome = true := by
  intro rhs
  let r := branch.readout
  let ns := declarationNames n b.recFormals
  have lam := openRuleBinders r.minorShape.equationBody ns
  have length := lam.spine
  rw [List.length_map,List.length_append,r.fieldCount] at length
  change (rhs.stripLams (o.prefixVars.length + member.ctors[j].numFields)).isSome = true at length
  rw [o.prefixLength single] at length
  refine ⟨?_,length⟩
  have inPre : branch.minor ∈ o.prefixVars :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? branch.minorAt))
  rw [r.minorShape.localExpr] at inPre
  have openR := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
  change OpensAs (((o.prefixVars ++ o.indices) ++ [o.major]).map (term ns id)) _ _ at openR
  simp only [List.append_assoc,List.map_append] at openR
  obtain ⟨_,pre⟩ := openR.first
  have prefixRefs := pre.references refs
  have minorRefs : (term ns id r.minorType).constsResolve E = true :=
    prefixRefs (term ns id (.fvar r.minorDepth r.minorType)) (List.mem_map_of_mem (f := term ns id) inPre)
  have branches := (reopenBinders (fun _ _ _ _ _ => id) r.minorShape.typeShape ns id).references minorRefs
  have fieldRefs : ∀ x ∈ r.fields.map (term ns id), x.constsResolve E = true := by
    intro x mem
    exact branches _ (by rw [List.map_append]; exact List.mem_append_left _ mem)
  have recRefs : (term ns id (apps (.const member.recursor.index
      (universes (b.numUniverses+b.large.toNat) 0)) o.prefixVars)).constsResolve E = true := by
    rw [apps,RecursorProof.translateApps]
    exact applicationResolves _ _ self prefixRefs
  have calls : ∀ call ∈ r.calls, (term ns id call).constsResolve E = true := by
    intro call mem
    rw [← branch.calls] at mem
    obtain ⟨info,inside,rfl⟩ := List.mem_map.mp mem
    apply info.references ns ?_ recRefs
    have inHyps : info.hypothesis ∈ r.hypotheses := by
      rw [← branch.hypotheses]
      exact List.mem_map_of_mem (f := RecursiveCallInfo.hypothesis) inside
    exact branches (term ns id info.hypothesis)
      (List.mem_map_of_mem (f := term ns id) (List.mem_append_right _ inHyps))
  apply lam.references
  · rw [apps,RecursorProof.translateApps]
    apply applicationResolves _ _ ?_ (fun _ h => by obtain ⟨call,mem,rfl⟩ := List.mem_map.mp h; exact calls call mem)
    rw [apps,RecursorProof.translateApps]
    exact applicationResolves _ _ (by rw [r.minorShape.localExpr]; exact minorRefs) fieldRefs
  · rw [List.map_append]
    intro x mem
    exact (List.mem_append.mp mem).elim (prefixRefs x) (fieldRefs x)

end VLean.Core.Families
