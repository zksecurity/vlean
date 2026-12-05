import Proof.Families.RecursiveErasure
import Proof.Families.RecursiveHypothesisRead
import Proof.Families.RecursiveMinorRead
import Proof.Families.RecursiveBranchData

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-! The minor premise of a recursive branch: the selected minor, applied
to the constructor's fields and to arbitrary members of the generated
induction-hypothesis types, lies in the motive at the constructor's
result indices and application. -/

variable {V : Type _} [ConLeche.SetTheory V]

/-- The readout's result indices are the stored type's result arguments
at the same valuation. -/
theorem RecursiveOpening.resultValues {b member ctor G params level n}
    (opening : RecursiveOpening b member ctor G params level n) (frame : OrderedBinders (params ++ opening.fields))
    {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat) (σ : Nat → V)
    {binders raw : List ConLeche.Expr}
    (stored : (ctor.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (params.length+ctor.numFields) = some
      (binders,ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt ctor.numFields params.length ++ raw))) :
    (opening.resultExprs.map (term (declarationNames n b.recFormals) id)).map (eval M φ σ ConLeche.ρ₀) =
      raw.map (eval M φ σ (pushList (argumentValues σ (params ++ opening.fields)) ConLeche.ρ₀)) := by
  let ns := declarationNames n b.recFormals
  let T := (ctor.toConstant.translate n (familyFormals b.numUniverses)).type
  let xs := (params ++ opening.fields).map (term ns id)
  let target := apps (recursiveFamily b member) (params ++ opening.resultExprs)
  let E := term ns id target
  have normalized : term ns id opening.shifted = T := translatedShift b n id opening.shift
  have inst : ConLeche.instPisWith xs T = some E := by
    have h := opening.rawTelescope.rawInstPis ns
    rwa [normalized] at h
  have len : xs.length = params.length+ctor.numFields := by simp [xs,opening.fieldCount]
  have strip : (T.stripPis (xs.length + 0)).isSome = true := by rw [Nat.add_zero,len,stored]; rfl
  have fvars : ∀ a ∈ xs, a.looseBVarsBounded 0 = true := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    rw [frame.locals x hx]; rfl
  have head : (piBody (xs.length+0) T).getAppFn =
      .const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param) := by
    rw [Nat.add_zero,len,← stripPis_snd_eq_piBody _ stored,ConLeche.Expr.getAppFn_mkAppN]; rfl
  have read := getAppArgs_instPisWithO (M := M) (φ := φ) (σ := σ) xs 0 ConLeche.ρ₀ [] fvars strip inst rfl head
  simp only [piBody,Nat.add_zero,pushList] at read
  have args : E.getAppArgs = (params ++ opening.resultExprs).map (term ns id) := by
    unfold E target apps recursiveFamily
    rw [RecursorProof.translateApps,ConLeche.Expr.getAppArgs_mkAppN]
    rfl
  rw [args,len,← stripPis_snd_eq_piBody _ stored,ConLeche.Expr.getAppArgs_mkAppN,
    argumentsEval ns σ ConLeche.ρ₀ _ frame] at read
  simp only [ConLeche.Expr.getAppArgs,List.nil_append,List.map_append] at read
  have tails := congrArg (List.drop params.length) read
  rw [List.drop_left' (by simp),List.drop_left' (by simp [ConLeche.structPsAt])] at tails
  exact tails

private theorem joinAbove {xs ys : List Expr} {d : Nat} (a : OrderedBinders xs) (b : LocalsAfter ys d)
    (below : ∀ x ∈ xs, x.fvb ≤ d) : OrderedBinders (xs ++ ys) := by
  have c := orderedOfLocals b
  refine ⟨fun x h => (List.mem_append.mp h).elim (a.locals x) (c.locals x),?_⟩
  rw [List.map_append,List.pairwise_append]
  refine ⟨a.increasing,c.increasing,?_⟩
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  have f : x.fvb = localDepth x + 1 := congrArg VLean.Expr.fvb (a.locals x hx)
  have := below x hx
  have := localsAfterDepth b hy
  omega

/-- The selected recursive minor, applied to the constructor's fields and
to any members `hs` of the generated hypothesis types (whose motive is
the prefix's motive value), lies in the motive at the constructor's
result indices `is` and its application. The generator's model `M₀`
reads each row's argument domains and indices as the actual model. -/
theorem RecursiveBranchReadout.minorValue {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {n : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o n j)
    (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (injective : Function.Injective n.constant)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses member.ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs hs is : List V)
    (prefixFit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+member.ctors[j].numFields)
      (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs))
    {ds rawIndices : List ConLeche.Expr}
    (stored : (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams+member.ctors[j].numFields) = some (ds,
      ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt member.ctors[j].numFields b.numParams ++ rawIndices)))
    (read : ∀ σ, rawIndices.map (eval m.M φ σ (pushList (xs.take b.numParams ++ fs) ConLeche.ρ₀)) = is)
    (M₀ : ConLeche.Name → List Nat → V)
    (transfer : ∀ info ∈ branch.infos, ∀ x ∈ info.argumentDomains ++ info.indices,
      ∀ (idx : Nat → Nat) (τ : Nat → V),
        eval M₀ φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) =
          eval m.M φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x))
    (count : hs.length = (branch.generated M₀ φ (xs.take b.numParams) fs).length)
    (hyps : ∀ (l : Nat) (h : V) (q : GenIh V), hs[l]? = some h →
      (branch.generated M₀ φ (xs.take b.numParams) fs)[l]? = some q →
      h ∈ˢ piTele q.tele (fun values => app (appList (xs.getD b.numParams empty) (q.is values)) (q.x values))) :
    appList (xs.getD (b.numParams+1+j) empty) (fs ++ hs) ∈ˢ appList (xs.getD b.numParams empty)
      (is ++ [appList (m.M (n.constant member.ctors[j].index) ((familyFormals b.numUniverses).map φ))
        (xs.take b.numParams ++ fs)]) := by
  let ns := declarationNames n b.recFormals
  let r := branch.readout
  let ctor := member.ctors[j]
  let ps := xs.take b.numParams
  let ΓF := withTypes Γ b roles b.formers
  have pc : o.params.length = b.numParams := o.former.paramCount
  -- Orders and lengths.
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have orderPF : OrderedBinders (o.prefixVars ++ r.fields) := order.join r.fieldOrder
  have orderAll : OrderedBinders ((o.prefixVars ++ r.fields) ++ r.hypotheses) := by
    apply joinAbove orderPF r.minorShape.orderedHyps
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Nat.le_trans (memberFvbBound h) (Nat.le_max_right _ _)
    · exact Nat.le_trans (memberFvbBound h) (Nat.le_max_left _ _)
  have plen := prefixFit.length_eq
  have takeLen : ps.length = b.numParams := by
    simp only [ps,List.length_take,plen,← pc]; simp [RecursiveFrame.prefixVars]
  have len := ctorFit.length_eq
  rw [List.length_append,takeLen] at len
  have flen : fs.length = r.fields.length := by rw [r.fieldCount]; exact Nat.add_left_cancel len
  have hypsInfos : branch.infos.map RecursiveCallInfo.hypothesis = r.hypotheses := branch.hypotheses
  have hlen : hs.length = r.hypotheses.length := by
    rw [count,← hypsInfos]; simp [RecursiveBranchReadout.generated]
  -- One valuation for the prefix, the fields and the hypotheses.
  obtain ⟨raw,all⟩ := placeArguments orderAll ((xs ++ fs) ++ hs) (by simp [plen,flen,hlen])
  simp only [argumentValues,List.map_append] at all
  obtain ⟨front,valH⟩ := List.append_inj all (by simp [plen,flen])
  obtain ⟨valP,valF⟩ := List.append_inj front (by simp [plen])
  change argumentValues raw o.prefixVars = xs at valP
  change argumentValues raw r.fields = fs at valF
  change argumentValues raw r.hypotheses = hs at valH
  have prefixList : xs = argumentValues raw o.params ++ raw o.motiveDepth :: argumentValues raw o.minors := by
    simpa [argumentValues,RecursiveFrame.prefixVars,RecursiveFrame.motive,localDepth] using valP.symm
  have psize : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,pc]
  have pv : ps = argumentValues raw o.params := by
    simp only [ps]; rw [prefixList,List.take_left' psize]
  have motiveVal : xs.getD b.numParams empty = raw o.motiveDepth := by
    simp [prefixList,List.getD_eq_getElem?_getD,psize]
  have args : argumentValues raw (o.params ++ r.fields) = ps ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw o.params ++ argumentValues raw r.fields = _
    rw [pv,valF]
  -- Members of the prefix and the fields.
  have formed := formedShift cc branch.certificate.formed r.shift n m staged φ
  have locs := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.former.shift n m old φ)).take o.params.length
  rw [List.take_append_length] at locs
  have size := r.rawTelescope.rawMembers m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    formed (by simpa only [List.take_append_length] using locs) raw (fun _ z => False.elim z)
  have T := translatedShift b n emptyWorld.index r.shift
  have fieldMembers := size (by
    change FitsS (evalTele _ _ _ _ _ (term ns emptyWorld.index r.shifted)) (argumentValues raw _)
    rw [T,List.length_append,pc,r.fieldCount,args]; exact ctorFit)
  have prefixMembers := o.readPrefix n φ raw xs valP rc prefixFit
  -- The minor's position in the prefix.
  have minorShape := r.minorShape
  have inPre : branch.minor ∈ o.prefixVars :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? branch.minorAt))
  have minorAt := branch.minorAt
  rw [minorShape.localExpr] at inPre minorAt
  have atMinor : xs.getD (b.numParams+1+j) empty = raw r.minorDepth := by
    rw [prefixList,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [psize]; omega),psize,
      show b.numParams+1+j.val-b.numParams = j.val+1 by omega,List.getElem?_cons_succ]
    simp only [argumentValues,List.getElem?_map,minorAt,Option.map_some,Option.getD_some,localDepth]
  have minorMem : raw r.minorDepth ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id r.minorType) :=
    prefixMembers _ inPre
  -- Each hypothesis value lies in its actual hypothesis type.
  have bound : r.minimumDepth = max (arrayFvb r.fields) (arrayFvb (o.params ++ .fvar o.motiveDepth o.motiveType :: o.minors)) :=
    r.minimumExact
  have motiveBound : (Expr.fvar o.motiveDepth o.motiveType).fvb ≤ r.minimumDepth := by
    rw [bound]
    exact Nat.le_trans (memberFvbBound (List.mem_append_right _ List.mem_cons_self)) (Nat.le_max_right _ _)
  have fieldsBound : arrayFvb r.fields ≤ r.minimumDepth := by rw [bound]; exact Nat.le_max_left _ _
  have psCount : ps.length = o.params.length := takeLen.trans pc.symm
  have rawFit : ∀ info ∈ branch.infos, FitsS (evalTele m.M φ ConLeche.σ₀ (o.params.length+info.position) ConLeche.ρ₀
      (term ns emptyWorld.index r.shifted)) (ps ++ fs.take info.position) := by
    intro info mem
    have pos : info.position < ctor.numFields := by
      have := (List.getElem?_eq_some_iff.mp (branch.aligned info mem).1).1
      rw [r.fieldCount] at this; exact this
    have strip : ((term ns emptyWorld.index r.shifted).stripPis (b.numParams+ctor.numFields)).isSome = true := by
      rw [T,← pc]
      change ((ctor.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
        (o.params.length+ctor.numFields)).isSome = true
      rw [r.stored]; rfl
    have full : FitsS (evalTele m.M φ ConLeche.σ₀ ((b.numParams+info.position)+(ctor.numFields-info.position))
        ConLeche.ρ₀ (term ns emptyWorld.index r.shifted)) (ps ++ fs) := by
      rw [show (b.numParams+info.position)+(ctor.numFields-info.position) = b.numParams+ctor.numFields by omega,T]
      exact ctorFit
    have split := (fitsS_evalTele_split _ _ ConLeche.ρ₀ (ps ++ fs)
      (stripPis_mono strip (by omega)) full).1
    rw [List.take_append,takeLen,Nat.add_sub_cancel_left,List.take_of_length_le (by omega)] at split
    rw [pc]; exact split
  have hypMem : ∀ x ∈ r.hypotheses, raw (localDepth x) ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id (localDomain x)) := by
    intro x hx
    rw [← hypsInfos] at hx
    obtain ⟨info,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp mem
    have value := branch.infos[l].hypothesisValue r.toRecursiveOpening injective r.annotationAt rfl
      (branch.aligned _ mem).1 (branch.aligned _ mem).2.1 motiveBound fieldsBound m staged φ formed locs M₀
      (transfer _ mem) ps fs raw psCount args (rawFit _ mem)
    change raw branch.infos[l].hypothesisDepth ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id branch.infos[l].hypothesisType)
    rw [value]
    have atH : hs[l]? = some (raw branch.infos[l].hypothesisDepth) := by
      rw [← valH,← hypsInfos]; simp [argumentValues,RecursiveCallInfo.hypothesis,localDepth,hl]
    have atQ : (branch.generated M₀ φ ps fs)[l]? =
        some (branch.infos[l].generated r.toRecursiveOpening M₀ φ ps fs) := by
      simp [RecursiveBranchReadout.generated,hl]; rfl
    have h := hyps l _ _ atH atQ
    rw [motiveVal] at h
    exact h
  -- Read the minor.
  have fieldMem : ∀ x ∈ r.fields, raw (localDepth x) ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id (localDomain x)) :=
    fun x hx => fieldMembers x (List.mem_append_right _ hx)
  have fit := minorShape.branchValues (orderedOfLocals r.fieldOrder) ns raw minorMem fieldMem hypMem
  have both : OrderedBinders (o.params ++ r.fields) := orderedOfLocals r.order
  have readIdx := r.toRecursiveOpening.resultValues both (M := m.M) φ raw
    (by rw [pc]; exact stored)
  rw [args,read raw] at readIdx
  have readIdx' : r.resultExprs.map (fun a => eval m.M φ raw ConLeche.ρ₀ (term ns id a)) = is := by
    rw [← readIdx,List.map_map]; rfl
  have motiveEval : eval m.M φ raw ConLeche.ρ₀ (term ns id (Expr.fvar o.motiveDepth o.motiveType)) =
      raw o.motiveDepth := by simp [term]
  have target := readApplication (M := m.M) (φ := φ) b n raw ctor.index (o.params ++ r.fields) both.locals
  rw [valF,valH,target,args] at fit
  rw [motiveEval,readIdx'] at fit
  rw [atMinor,motiveVal,appList_append (raw o.motiveDepth) is]
  exact fit

end VLean.Core.Families
