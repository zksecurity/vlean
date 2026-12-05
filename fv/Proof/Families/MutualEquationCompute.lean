import Proof.Families.MutualBranch
import Proof.Families.RecursiveRuleCompute

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Read the checked equation on its common prefix and fields, retaining
its actual recursive call expressions and its exact minor position. -/
theorem MutualBranchReadout.computeEquation {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {n : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].ctors[j].rhs)
    {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (typed : WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (b.members[i].recursor.translate n b.recFormals).type)
    (prefixFit : FitsS (teleS m.M φ L.prefixVars.length (b.members[i].recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+b.members[i].ctors[j].numFields)
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type)
      (xs.take b.numParams ++ fs))
    {k : Nat} (minorAt : L.prefixVars[k]? = some (family.constructorLayout i j).minor) :
    ∃ raw : Nat → V, argumentValues raw L.prefixVars = xs ∧
      argumentValues raw (family.constructorLayout i j).fields = fs ∧
      xs.take b.numParams = argumentValues raw L.params ∧
      (appList (evalS m.M φ (blockRule b n b.members[i].ctors[j]).rhs) (xs ++ fs) =
        appList (xs.getD k empty) (fs ++ (family.constructorLayout i j).calls.map
          (fun call => eval m.M φ raw ConLeche.ρ₀ (term (declarationNames n b.recFormals) id call))) ∧
        SpineOk (evalS m.M φ (blockRule b n b.members[i].ctors[j]).rhs) (xs ++ fs)) := by
  let ns := declarationNames n b.recFormals
  let r := branch.readout
  let T := (b.members[i].recursor.translate n b.recFormals).type
  obtain ⟨raw,vp,vf,pv,_,values⟩ := family.constructorArguments i r branch.certificate.formed
    fc cc rc m old staged φ xs fs prefixFit ctorFit
  have order : OrderedBinders L.prefixVars := (orderedOfLocals (family.memberAt i).recursor.localOrder).left.left
  have inPre := List.mem_of_getElem? minorAt
  rw [r.minorShape.localExpr] at inPre minorAt
  have openR := reopenBinders (fun _ _ _ _ _ => id) (family.memberAt i).recursor.typeShape ns id
  change OpensAs (((L.prefixVars ++ (family.memberLayout i).indices) ++ [Expr.fvar (family.memberLayout i).majorDepth (apps (recursiveFamily b b.members[i]) (L.params ++ (family.memberLayout i).indices))]).map (term ns id)) T _ at openR
  simp only [List.append_assoc,List.map_append] at openR
  obtain ⟨_,preOpen⟩ := openR.first
  have noVar : T.hasFvar = false := translatedNoFvar ns rc.1
  have formed : WellDenoted m.M φ raw ConLeche.ρ₀ T :=
    (WD_fvar_irrel noVar ConLeche.σ₀ raw ConLeche.ρ₀).mp typed
  have leaves : FvarsOk m.M φ raw T := by
    intro leaf hit
    rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar noVar] at hit
    contradiction
  have computed := r.minorShape.compute ns raw order r.fieldOrder inPre preOpen formed leaves values
  have closed := translatedNoFvar ns rhsClosed.1
  rw [vp,vf,eval_fvar_irrel closed raw ConLeche.σ₀ ConLeche.ρ₀] at computed
  have atMinor : xs.getD k empty = raw (family.constructorLayout i j).minorDepth := by
    rw [← vp,List.getD_eq_getElem?_getD,argumentValues,List.getElem?_map,minorAt]
    rfl
  rw [← atMinor] at computed
  exact ⟨raw,vp,vf,pv,computed⟩

end VLean.Core.Families
