import Proof.Families.RecursiveRuleCompute
import Proof.Families.RecursiveRuleSyntax
import Proof.Families.RecursivePrefixRead

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Read the published RHS at the fitting prefix and fields, preserving
the actual call expressions for their later comparison with the leaf. -/
theorem RecursiveBranchReadout.computeEquation {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {n : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o n j) (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    {M : ConLeche.Name → List Nat → V} (agree : AgreeOn E m.M M)
    (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (typed : WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (prefixFit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    ∃ raw : Nat → V, argumentValues raw o.prefixVars = xs ∧ argumentValues raw branch.readout.fields = fs ∧
      xs.take b.numParams = argumentValues raw o.params ∧ xs.getD b.numParams empty = raw o.motiveDepth ∧
      (appList (evalS M φ (blockRule b n member.ctors[j]).rhs) (xs ++ fs) =
        appList (xs.getD (b.numParams+1+j) empty) (fs ++ branch.readout.calls.map
          (fun call => eval M φ raw ConLeche.ρ₀ (term (declarationNames n b.recFormals) id call))) ∧
        SpineOk (evalS M φ (blockRule b n member.ctors[j]).rhs) (xs ++ fs)) := by
  let ns := declarationNames n b.recFormals
  let r := branch.readout
  let T := (member.recursor.translate n b.recFormals).type
  obtain ⟨raw,vp,vf,pv,mot,values⟩ := o.constructorArguments family openFormer r branch.certificate.formed
    fc cc rc n m old staged φ xs fs prefixFit ctorFit
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have inPre : branch.minor ∈ o.prefixVars :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? branch.minorAt))
  have minorAt := branch.minorAt
  rw [r.minorShape.localExpr] at inPre minorAt
  have openR := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
  change OpensAs (((o.prefixVars ++ o.indices) ++ [o.major]).map (term ns id)) T _ at openR
  simp only [List.append_assoc,List.map_append] at openR
  obtain ⟨_,preOpen⟩ := openR.first
  have preRefs := preOpen.references refs
  have minorRefs := preRefs (term ns id (.fvar r.minorDepth r.minorType))
    (List.mem_map_of_mem (f := term ns id) inPre)
  have fieldRefs := (reopenBinders (fun _ _ _ _ _ => id) r.minorShape.typeShape ns id).references minorRefs
  have members : BinderMembers (M := M) (φ := φ) raw ConLeche.ρ₀
      ((o.prefixVars ++ r.fields).map (term ns id)) := by
    intro d A hit
    have resolved : A.constsResolve E = true := by
      have all : (ConLeche.Expr.fvar d A).constsResolve E = true := by
        rw [List.map_append] at hit
        exact (List.mem_append.mp hit).elim (preRefs _) (fun h => fieldRefs _ (by
          rw [List.map_append]; exact List.mem_append_left _ h))
      exact all
    rw [← eval_congr_M agree ConLeche.ρ₀ resolved]
    exact values d A hit
  have noVar : T.hasFvar = false := translatedNoFvar ns rc.1
  have formed : WellDenoted M φ raw ConLeche.ρ₀ T :=
    (WD_fvar_irrel noVar ConLeche.σ₀ raw ConLeche.ρ₀).mp ((WD_congr_M agree ConLeche.ρ₀ refs).mp typed)
  have leaves : FvarsOk M φ raw T := by
    intro leaf hit
    rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar noVar] at hit
    contradiction
  have computed := r.minorShape.compute ns raw order r.fieldOrder inPre preOpen formed leaves members
  have closed := translatedNoFvar ns rhsClosed.1
  have vp' : argumentValues raw (o.params ++ .fvar o.motiveDepth o.motiveType :: o.minors) = xs := vp
  rw [vp',vf,eval_fvar_irrel closed raw ConLeche.σ₀ ConLeche.ρ₀] at computed
  have placement : xs = argumentValues raw o.params ++ raw o.motiveDepth :: argumentValues raw o.minors := by
    simpa [argumentValues,RecursiveFrame.prefixVars,RecursiveFrame.motive,localDepth] using vp.symm
  have count : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,o.former.paramCount]
  have atMinor : xs.getD (b.numParams+1+j) empty = raw r.minorDepth := by
    rw [placement,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [count]; omega),count,
      show b.numParams+1+j.val-b.numParams = j.val+1 by omega,List.getElem?_cons_succ]
    simp only [argumentValues,List.getElem?_map,minorAt,Option.map_some,Option.getD_some,localDepth]
  rw [← atMinor] at computed
  exact ⟨raw,vp,vf,pv,mot,computed⟩

end VLean.Core.Families
