import Proof.Families.MutualEquationCompute
import Proof.Families.MutualCallValue
import Proof.Families.RecursiveCallsCompute

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

theorem MutualOpening.prefixOfConstructorFit {b L own member ctor cl Γ names}
    (opening : MutualOpening b L own member ctor cl Γ names) (numParams : L.params.length = b.numParams)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs : List V)
    (count : ps.length = b.numParams)
    (fit : FitsS (teleS M φ (b.numParams+ctor.numFields)
      (ctor.toConstant.translate names (familyFormals b.numUniverses)).type) (ps ++ fs))
    (i : Nat) (valid : i ≤ ctor.numFields) :
    FitsS (evalTele M φ ConLeche.σ₀ (L.params.length+i) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index cl.shifted)) (ps ++ fs.take i) := by
  let ns := declarationNames names b.recFormals
  have translated := translatedShift b names emptyWorld.index opening.shift
  have strip : ((term ns emptyWorld.index cl.shifted).stripPis (b.numParams+ctor.numFields)).isSome = true := by
    rw [translated,← numParams]
    change ((ctor.toConstant.translate names (familyFormals b.numUniverses)).type.stripPis
      (L.params.length+ctor.numFields)).isSome = true
    rw [opening.stored]; rfl
  have full : FitsS (evalTele M φ ConLeche.σ₀ ((b.numParams+i)+(ctor.numFields-i)) ConLeche.ρ₀
      (term ns emptyWorld.index cl.shifted)) (ps ++ fs) := by
    rw [show (b.numParams+i)+(ctor.numFields-i) = b.numParams+ctor.numFields by omega,translated]
    exact fit
  have split := (fitsS_evalTele_split _ _ ConLeche.ρ₀ (ps ++ fs) (stripPis_mono strip (by omega)) full).1
  rw [List.take_append,count,Nat.add_sub_cancel_left,List.take_of_length_le (by omega)] at split
  rw [numParams]
  exact split

/-- The actual closed calls compute the lambda values of their own target
recursors, all read at the same parameter, motive and minor prefix. -/
theorem MutualBranchReadout.computeCalls {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {n : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j) (injective : Function.Injective n.constant)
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
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs))
    (M₀ : ConLeche.Name → List Nat → V)
    (transfer : ∀ info ∈ branch.infos, ∀ x ∈ info.argumentDomains ++ info.indices,
      ∀ idx τ, eval M₀ φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) =
        eval m.M φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x))
    (leaves : Nat → V)
    (read : ∀ t (ht : t < b.members.length),
      m.M (n.constant b.members[t].recursor.index) (b.recFormals.map φ) = leaves t)
    {k : Nat} (minorAt : L.prefixVars[k]? = some (family.constructorLayout i j).minor) :
    appList (evalS m.M φ (blockRule b n b.members[i].ctors[j]).rhs) (xs ++ fs) =
      appList (xs.getD k empty) (fs ++
        (branch.generated M₀ φ (xs.take b.numParams) fs).map (fun q => lamTele q.tele (fun values =>
          appList (leaves q.t) (xs ++ q.is values ++ [q.x values])))) ∧
      SpineOk (evalS m.M φ (blockRule b n b.members[i].ctors[j]).rhs) (xs ++ fs) := by
  let ns := declarationNames n b.recFormals
  let r := branch.readout
  let cl := family.constructorLayout i j
  let ps := xs.take b.numParams
  obtain ⟨raw,vp,vf,pv,compute⟩ := branch.computeEquation fc cc rc rhsClosed m old staged
    φ xs fs typed prefixFit ctorFit minorAt
  have order : OrderedBinders L.prefixVars := (orderedOfLocals (family.memberAt i).recursor.localOrder).left.left
  have length : ps.length = b.numParams := by
    simp only [ps,List.length_take,prefixFit.length_eq,← family.paramsCount,L.prefixVars_eq,List.length_append]
    omega
  have allValues : argumentValues raw (L.params ++ cl.fields) = ps ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw L.params ++ argumentValues raw cl.fields = _
    rw [← pv,vf]
  have formed := formedShift cc branch.certificate.formed r.shift n m staged φ
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have former := (family.memberAt first).former
  have opened : Opens ann (withTypes Γ b roles b.formers) false 0 (family.memberLayout first).shifted
      (L.params ++ (family.memberLayout first).indices)
      ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
      (family.memberLayout first).terminal := by simpa [first] using former.telescope
  have shared := (opened.sharedLocals m (agreementsAtFormals staged b.recFormals)
    (formedShift (fc _ (List.getElem_mem first.isLt)) (family.formed _ (List.getElem_mem first.isLt))
      former.shift n m old φ)).take L.params.length
  rw [List.take_append_length] at shared
  have fieldsBound : arrayFvb cl.fields ≤ r.minimumDepth := Nat.le_max_left _ _
  have applied (info : MutualCallInfo ann (withTypes Γ b roles b.formers) b L.params L.prefixVars L.motives r.minimumDepth) :
      eval m.M φ raw ConLeche.ρ₀ (term ns id (apps (recursorHead b info.targetMember) L.prefixVars)) =
        appList (leaves info.targetIndex) xs := by
    rw [apps,RecursorProof.translateApps,eval_mkAppN_appList,argumentsEval ns raw _ _ order,vp]
    simp only [recursorHead,term,eval_const]
    rw [show (universes (b.numUniverses+b.large.toNat) 0).map (level ns) = b.recFormals.map .param from directRecFormals b n]
    simp only [List.map_map,Function.comp_def,ConLeche.Level.eval]
    have ht := (List.getElem?_eq_some_iff.mp info.memberAt).1
    have target := (List.getElem?_eq_some_iff.mp info.memberAt).2
    rw [← target]
    exact congrArg (fun v => appList v xs) (read info.targetIndex ht)
  have calls : cl.calls.map (fun call => eval m.M φ raw ConLeche.ρ₀ (term ns id call)) =
      (branch.generated M₀ φ ps fs).map (fun q => lamTele q.tele (fun values =>
        appList (leaves q.t) (xs ++ q.is values ++ [q.x values]))) := by
    rw [← branch.calls,MutualBranchReadout.generated,List.map_map,List.map_map]
    apply List.map_congr_left
    intro info mem
    have aligned := branch.aligned info mem
    have valid : info.position ≤ b.members[i].ctors[j].numFields := by
      have bound := (List.getElem?_eq_some_iff.mp aligned.1).1
      rw [r.fieldCount] at bound; omega
    have fit := r.toMutualOpening.prefixOfConstructorFit family.paramsCount m.M φ ps fs length ctorFit info.position valid
    have recBound : (apps (recursorHead b info.targetMember) L.prefixVars).fvb ≤ r.minimumDepth := by
      rw [appsFvb]
      change max 0 (arrayFvb L.prefixVars) ≤ _
      rw [Nat.zero_max]
      exact Nat.le_max_right _ _
    have value := info.callValue r.toMutualOpening injective rfl r.annotationAt rfl aligned.1 aligned.2.1 recBound fieldsBound
      m staged φ formed shared M₀ (transfer info mem) ps fs raw (length.trans family.paramsCount.symm) allValues fit
    dsimp only [Function.comp_apply,ns]
    rw [value,applied info]
    apply lamTele_congr
    intro values fits
    rw [appList_append,appList_append]
    rfl
  rw [calls] at compute
  exact compute

end VLean.Core.Families
