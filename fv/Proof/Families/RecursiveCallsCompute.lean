import Proof.Families.RecursiveEquationCompute
import Proof.Families.RecursiveCallValue
import Proof.Families.DirectRecursiveBody

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

theorem appsFvb (head : Expr) (args : List Expr) :
    (apps head args).fvb = max head.fvb (arrayFvb args) := by
  induction args generalizing head with
  | nil => simp [apps,arrayFvb]
  | cons a args ih =>
    change (apps (.app head a) args).fvb = _
    rw [ih]
    exact Nat.max_assoc ..

theorem RecursiveOpening.prefixOfConstructorFit {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names) (numParams : params.length = b.numParams)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs : List V)
    (count : ps.length = b.numParams)
    (fit : FitsS (teleS M φ (b.numParams+ctor.numFields)
      (ctor.toConstant.translate names (familyFormals b.numUniverses)).type) (ps ++ fs))
    (i : Nat) (valid : i ≤ ctor.numFields) :
    FitsS (evalTele M φ ConLeche.σ₀ (params.length+i) ConLeche.ρ₀
      (term (declarationNames names b.recFormals) emptyWorld.index opening.shifted)) (ps ++ fs.take i) := by
  let ns := declarationNames names b.recFormals
  have translated := translatedShift b names emptyWorld.index opening.shift
  have strip : ((term ns emptyWorld.index opening.shifted).stripPis (b.numParams+ctor.numFields)).isSome = true := by
    rw [translated,← numParams]
    change ((ctor.toConstant.translate names (familyFormals b.numUniverses)).type.stripPis
      (params.length+ctor.numFields)).isSome = true
    rw [opening.stored]; rfl
  have full : FitsS (evalTele M φ ConLeche.σ₀ ((b.numParams+i)+(ctor.numFields-i)) ConLeche.ρ₀
      (term ns emptyWorld.index opening.shifted)) (ps ++ fs) := by
    rw [show (b.numParams+i)+(ctor.numFields-i) = b.numParams+ctor.numFields by omega,translated]
    exact fit
  have split := (fitsS_evalTele_split _ _ ConLeche.ρ₀ (ps ++ fs) (stripPis_mono strip (by omega)) full).1
  rw [List.take_append,count,Nat.add_sub_cancel_left,List.take_of_length_le (by omega)] at split
  rw [numParams]
  exact split

/-- The selected equation computes the minor on its fields and the
actual lambda calls, with the recursor read at its selected leaf. -/
theorem RecursiveBranchReadout.computeCalls {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {n : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o n j) (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (injective : Function.Injective n.constant)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (typed : WellDenoted m.M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (prefixFit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs))
    (M₀ : ConLeche.Name → List Nat → V)
    (transfer : ∀ info ∈ branch.infos, ∀ x ∈ info.argumentDomains ++ info.indices,
      ∀ idx τ, eval M₀ φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) =
        eval m.M φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x))
    (leaf : V) (read : m.M (n.constant member.recursor.index) (b.recFormals.map φ) = leaf) :
    appList (evalS m.M φ (blockRule b n member.ctors[j]).rhs) (xs ++ fs) =
      appList (xs.getD (b.numParams+1+j) empty) (fs ++
        (branch.generated M₀ φ (xs.take b.numParams) fs).map (fun q => lamTele q.tele (fun values =>
          appList leaf (xs ++ q.is values ++ [q.x values])))) ∧
      SpineOk (evalS m.M φ (blockRule b n member.ctors[j]).rhs) (xs ++ fs) := by
  let ns := declarationNames n b.recFormals
  let r := branch.readout
  let ps := xs.take b.numParams
  let recApplied := apps (.const member.recursor.index (universes (b.numUniverses+b.large.toNat) 0)) o.prefixVars
  obtain ⟨raw,vp,vf,pv,mot,compute⟩ := branch.computeEquation family openFormer fc cc rc rhsClosed m old staged
    (fun _ _ => rfl) refs φ xs fs typed prefixFit ctorFit
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have length : ps.length = b.numParams := by
    simp only [ps,List.length_take,prefixFit.length_eq,← o.former.paramCount]
    simp [RecursiveFrame.prefixVars]
  have allValues : argumentValues raw (o.params ++ r.fields) = ps ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw o.params ++ argumentValues raw r.fields = _
    rw [← pv,vf]
  have formed := formedShift cc branch.certificate.formed r.shift n m staged φ
  have shared := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.former.shift n m old φ)).take o.params.length
  rw [List.take_append_length] at shared
  have recBound : recApplied.fvb ≤ r.minimumDepth := by
    rw [appsFvb]
    change max 0 (arrayFvb o.prefixVars) ≤ r.minimumDepth
    rw [Nat.zero_max,r.minimumExact]
    exact Nat.le_max_right _ _
  have fieldsBound : arrayFvb r.fields ≤ r.minimumDepth := by rw [r.minimumExact]; exact Nat.le_max_left _ _
  have applied : eval m.M φ raw ConLeche.ρ₀ (term ns id recApplied) = appList leaf xs := by
    dsimp only [recApplied]
    rw [apps,RecursorProof.translateApps,eval_mkAppN_appList,argumentsEval ns raw _ _ order,vp]
    simp only [term,eval_const]
    rw [show (universes (b.numUniverses+b.large.toNat) 0).map (level ns) = b.recFormals.map .param from directRecFormals b n]
    simp only [List.map_map,Function.comp_def,ConLeche.Level.eval]
    change appList (m.M (n.constant member.recursor.index) (b.recFormals.map φ)) xs = _
    rw [read]
  dsimp only [recApplied,RecursiveFrame.prefixVars,RecursiveFrame.motive,ns] at applied
  have calls : r.calls.map (fun call => eval m.M φ raw ConLeche.ρ₀ (term ns id call)) =
      (branch.generated M₀ φ ps fs).map (fun q => lamTele q.tele (fun values =>
        appList leaf (xs ++ q.is values ++ [q.x values]))) := by
    rw [← branch.calls,RecursiveBranchReadout.generated,List.map_map,List.map_map]
    apply List.map_congr_left
    intro info mem
    have aligned := branch.aligned info mem
    have valid : info.position ≤ member.ctors[j].numFields := by
      have bound := (List.getElem?_eq_some_iff.mp aligned.1).1
      rw [r.fieldCount] at bound; omega
    have fit := r.toRecursiveOpening.prefixOfConstructorFit o.former.paramCount m.M φ ps fs length ctorFit info.position valid
    have value := info.callValue r.toRecursiveOpening injective r.annotationAt rfl aligned.1 aligned.2.1 recBound fieldsBound
      m staged φ formed shared M₀ (transfer info mem) ps fs raw (length.trans o.former.paramCount.symm) allValues fit
    dsimp only [Function.comp_apply,ns]
    rw [value,applied]
    apply lamTele_congr
    intro values fits
    rw [appList_append,appList_append]
    rfl
  rw [calls] at compute
  exact compute

end VLean.Core.Families
