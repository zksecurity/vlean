import Proof.Families.RecursorBranch

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- At the original universe assignment, beta reduction of the published
rule selects the minor at its ordinal and applies it to every field. -/
theorem Equation.compute {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} {j} (eq : Equation r roles j) (h : r.Checked roles)
    (family : PlainMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (body : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (typed : WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (prefixFit : FitsS (teleS m.M φ r.pre.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    let rhs := evalS m.M φ (term (declarationNames n b.recFormals) id member.ctors[j].rhs)
    appList rhs (xs ++ fs) = appList (xs.getD (b.numParams+1+j) empty) fs ∧ SpineOk rhs (xs ++ fs) := by
  intro rhs
  let ns := declarationNames n b.recFormals
  obtain ⟨raw,vp,vf,_,_,mn,all⟩ := eq.arguments h family fc cc rc n m old staged φ xs fs prefixFit ctorFit
  have closed := translatedNoFvar ns body.1
  have wd := (WD_fvar_irrel closed ConLeche.σ₀ raw ConLeche.ρ₀).mp (eq.denoted h rc body n φ typed)
  have read := (openRuleBinders eq.rhsClose ns).beta raw ConLeche.ρ₀ all wd
  have value : eval m.M φ raw ConLeche.ρ₀ (term ns id member.ctors[j].rhs) = rhs :=
    eval_fvar_irrel closed raw ConLeche.σ₀ ConLeche.ρ₀
  have ord := (orderedOfLocals h.order).left.join eq.order
  have args : argumentValues raw (r.pre ++ eq.fields) = xs ++ fs := by
    simpa only [← vp,← vf,argumentValues,List.map_append]
  rw [argumentsEval ns raw _ _ ord,args,value] at read
  unfold apps at read
  rw [RecursorProof.translateApps,eval_mkAppN_appList,argumentsEval ns raw _ _ (orderedOfLocals eq.order),vf] at read
  rw [mn]
  exact read

end VLean.Core.Families
