/- Finite checks for the environment used to transport Nat certificates.
A slice need not replay theorem proofs. It must keep all resolved records
read by the kernel, including the constructors named by recursor rules
and the projection table bodies. -/
import ConLeche.Verify.EnvExt

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche ConLeche.Verify

private def termOK (E : Env) (ps : List Name) (k : Nat) (e : ConLeche.Expr) : Bool :=
  !e.hasFvar && e.allLevelParamsDefined ps && e.constsResolve E && e.looseBVarsBounded k

private theorem termOK_read {E : Env} {ps k e} (h : termOK E ps k e = true) :
    e.hasFvar = false ∧ e.allLevelParamsDefined ps = true ∧ e.constsResolve E = true ∧
      e.looseBVarsBounded k = true := by
  simpa only [termOK,Bool.and_eq_true,Bool.not_eq_true',and_assoc] using h

private def storedCtor (E : Env) (n : Name) : Bool :=
  match E.find? n with
  | some (.ctorInfo ..) => true
  | _ => false

private theorem storedCtor_read {E : Env} {n} (ok : storedCtor E n = true) :
    ∃ cvj cnP cnF T, E.find? n = some (.ctorInfo cvj cnP cnF T) := by
  cases h : E.find? n with
  | none => simp [storedCtor,h] at ok
  | some ci =>
    cases ci <;> simp only [storedCtor,h,reduceCtorEq] at ok
    rename_i cv p f T
    exact ⟨cv,p,f,T,rfl⟩

private def extraOK (E : Env) : ConstantInfo → Bool
  | .defnInfo cv v _ => termOK E cv.levelParams 0 v
  | .indInfo cv caps => !caps.neverZero || (formerZ cv).isNever
  | .ctorInfo cv _ _ T =>
    match cv.type.piResult.getAppFn with
    | .const k _ => k == T
    | _ => false
  | .recInfo cv _ _ _ rules =>
    rules.all fun r => decide (r.fire = .plain) && termOK E cv.levelParams 0 r.rhs && storedCtor E r.ctor
  | _ => true

private def constOK (E : Env) (ci : ConstantInfo) : Bool :=
  termOK E ci.toConstantVal.levelParams 0 ci.toConstantVal.type && litShapeOk ci &&
    recRulesBindB ci && extraOK E ci

private def tableOK (E : Env) (t : ProjTable) : Bool :=
  (E.find? t.structName).isSome && (E.find? t.ctor).isSome && t.bodies.size == t.numFields &&
    t.bodies.toList.all (termOK E t.levelParams (t.numParams+1))

/-- The extra guard names required for a Nat certificate. They are present
in the checked arithmetic auxiliary, independently of admission order. -/
def certificateSliceOK (E : Env) : Bool :=
  E.consts.all (constOK E) && E.tables.all (tableOK E) &&
    [natName,natZeroName,natSuccName,boolTrueName,boolFalseName].all fun n => (E.find? n).isSome

/-- This finite check allows a closed certificate in a small *reference*
environment and moves it to the real model once the exact reads agree. -/
theorem storedFactsOfSliceOK {E : Env} (ok : certificateSliceOK E = true) : StoredFacts E := by
  obtain ⟨⟨consts,tables⟩,guards⟩ := by
    simpa only [certificateSliceOK,Bool.and_eq_true,List.all_eq_true] using ok
  have checkC (ci : ConstantInfo) (mem : ci ∈ E.consts) :
      ((termOK E ci.toConstantVal.levelParams 0 ci.toConstantVal.type = true ∧ litShapeOk ci = true) ∧
        recRulesBindB ci = true) ∧ extraOK E ci = true := by
    simpa only [constOK,Bool.and_eq_true] using consts ci mem
  have checkT (t : ProjTable) (mem : t ∈ E.tables) :
      (((E.find? t.structName).isSome = true ∧ (E.find? t.ctor).isSome = true) ∧ t.bodies.size = t.numFields) ∧
        ∀ x ∈ t.bodies.toList, termOK E t.levelParams (t.numParams+1) x = true := by
    simpa only [tableOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] using tables t mem
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro ci mem
    obtain ⟨hfv,hlps,hr,hbv⟩ := termOK_read (checkC ci mem).1.1.1
    refine ⟨hfv,hlps,hr,hbv,?_,?_⟩
    · intro cv v hint same; subst ci
      exact termOK_read (checkC _ mem).2
    · intro cv mI rP isK rules same r rm
      subst ci
      have h := List.all_eq_true.mp (checkC _ mem).2 r rm
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨fv,lps,res,bv⟩ := termOK_read h.1.2
      exact ⟨fv,lps,res,bv,fun _ _ impossible => by rw [h.1.1] at impossible; contradiction⟩
  · exact fun ci mem => (checkC ci mem).1.1.2
  · intro t mem
    have facts := checkT t mem
    refine ⟨facts.1.1.1,facts.1.2,?_⟩
    intro i b hit
    exact termOK_read (facts.2 _ (by simpa using Array.mem_of_getElem? hit))
  · intro ci mem cv caps eq never
    subst ci
    simpa only [extraOK,never,Bool.not_true,Bool.false_or] using (checkC _ mem).2
  · intro ci mem cv nP nF T eq
    subst ci
    have stored := (checkC _ mem).2
    cases head : cv.type.piResult.getAppFn <;> simp only [extraOK,head,reduceCtorEq,beq_iff_eq] at stored
    rename_i k levels
    exact ⟨levels,stored ▸ rfl⟩
  · exact fun ci mem => ruleWF_of_recRulesBindB (checkC ci mem).1.2
  · intro _
    exact ⟨guards _ (by decide),guards _ (by decide),guards _ (by decide)⟩
  · intro k cv mI rP isK rs found r rm
    have read := List.all_eq_true.mp (checkC _ (Env.find?_mem found)).2 r rm
    exact storedCtor_read (Bool.and_eq_true_iff.mp read).2
  · exact fun _ t found => (checkT t (Env.findTable?_mem found).1).1.1.2
  · intro _
    exact ⟨guards _ (by decide),guards _ (by decide)⟩

end VLean.TermAdmission
