import Proof.Families.MutualBranchData
import Proof.Families.MutualHypothesisRead
import Proof.Families.MutualConstructorArguments
import Proof.Families.RecursiveBranch

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-! The minor premise of a mutual branch: the selected minor, applied to
the constructor's fields and to arbitrary members of the generated
induction-hypothesis types (each at its own target member's motive), lies
in the constructor's own motive at its result indices and application. -/

variable {V : Type _} [ConLeche.SetTheory V]

/-- The readout's result indices are the stored type's result arguments
at the same valuation. -/
theorem MutualOpening.resultValues {b L i member c cl G n}
    (opening : MutualOpening b L i member c cl G n) (frame : OrderedBinders (L.params ++ cl.fields))
    {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat) (σ : Nat → V)
    {binders raw : List ConLeche.Expr}
    (stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (L.params.length+c.numFields) = some
      (binders,ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields L.params.length ++ raw))) :
    (cl.resultIndices.map (term (declarationNames n b.recFormals) id)).map (eval M φ σ ConLeche.ρ₀) =
      raw.map (eval M φ σ (pushList (argumentValues σ (L.params ++ cl.fields)) ConLeche.ρ₀)) := by
  let ns := declarationNames n b.recFormals
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let xs := (L.params ++ cl.fields).map (term ns id)
  let target := apps (recursiveFamily b member) (L.params ++ cl.resultIndices)
  let E := term ns id target
  have normalized : term ns id cl.shifted = T := translatedShift b n id opening.shift
  have inst : ConLeche.instPisWith xs T = some E := by
    have h := opening.rawTelescope.rawInstPis ns
    rwa [normalized] at h
  have len : xs.length = L.params.length+c.numFields := by simp [xs,opening.fieldCount]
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
  have args : E.getAppArgs = (L.params ++ cl.resultIndices).map (term ns id) := by
    unfold E target apps recursiveFamily
    rw [RecursorProof.translateApps,ConLeche.Expr.getAppArgs_mkAppN]
    rfl
  rw [args,len,← stripPis_snd_eq_piBody _ stored,ConLeche.Expr.getAppArgs_mkAppN,
    argumentsEval ns σ ConLeche.ρ₀ _ frame] at read
  simp only [ConLeche.Expr.getAppArgs,List.nil_append,List.map_append] at read
  have tails := congrArg (List.drop L.params.length) read
  rw [List.drop_left' (by simp),List.drop_left' (by simp [ConLeche.structPsAt])] at tails
  exact tails

theorem flatMapGetElem? {α β : Type _} (f : α → List β) :
    ∀ (l : List α) (i j : Nat) (hi : i < l.length), j < (f l[i]).length →
      (l.flatMap f)[((l.take i).map (fun a => (f a).length)).sum + j]? = (f l[i])[j]?
  | [], _, _, hi, _ => absurd hi (by simp)
  | a :: l, 0, j, _, hj => by
    simp only [List.flatMap_cons,List.take_zero,List.map_nil,List.sum_nil,Nat.zero_add]
    exact List.getElem?_append_left (l₂ := List.flatMap f l) hj
  | a :: l, i+1, j, hi, hj => by
    simp only [List.flatMap_cons,List.take_succ_cons,List.map_cons,List.sum_cons]
    rw [List.getElem?_append_right (by omega),
      show (f a).length + ((l.take i).map (fun a => (f a).length)).sum + j - (f a).length =
        ((l.take i).map (fun a => (f a).length)).sum + j by omega]
    exact flatMapGetElem? f l i j (by simpa using hi) hj

/-- The minor of constructor `j` of member `i` sits after the parameters,
every motive, and the minors of all earlier members' constructors. -/
theorem MutualFamily.minorAt {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
    L.prefixVars[b.numParams + b.members.length +
      ((b.members.take i).map (fun m => m.ctors.length)).sum + j]? =
      some (family.constructorLayout i j).minor := by
  have li : i.val < L.members.length := by rw [family.memberCount]; exact i.isLt
  have lj : j.val < ((L.members[i.val]).ctors.map (·.minor)).length := by
    simp only [List.length_map]
    change j.val < (family.memberLayout i).ctors.length
    rw [(family.memberAt i).ctorCount]; exact j.isLt
  have counts : (L.members.take i).map (fun ml => (ml.ctors.map (·.minor)).length) =
      (b.members.take i).map (fun m => m.ctors.length) := by
    simp only [List.length_map]
    rw [List.map_take,List.map_take,family.constructorCounts]
  have inner := flatMapGetElem? (fun ml : MutualMemberLayout => ml.ctors.map (·.minor)) L.members i j li lj
  rw [counts] at inner
  show (L.params ++ L.motives ++ L.minors)[_]? = _
  rw [List.getElem?_append_right (by simp [family.paramsCount,family.motivesCount]; omega)]
  simp only [List.length_append,family.paramsCount,family.motivesCount]
  rw [show b.numParams + b.members.length + ((b.members.take i).map (fun m => m.ctors.length)).sum + j -
      (b.numParams + b.members.length) = ((b.members.take i).map (fun m => m.ctors.length)).sum + j by omega]
  change (L.members.flatMap fun ml => ml.ctors.map (·.minor))[_]? = _
  rw [inner,List.getElem?_map]
  change ((family.memberLayout i).ctors[j.val]?).map (·.minor) = _
  rw [List.getElem?_eq_getElem (by rw [(family.memberAt i).ctorCount]; exact j.isLt)]
  rfl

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

/-- The minor of constructor `j` of member `i`, at position `k` of the
common prefix, applied to the constructor's fields and to any members
`hs` of the generated hypothesis types, lies in member `i`'s motive at the
constructor's result indices `is` and its application. Each generated
hypothesis reads its own target member's motive slot. -/
theorem MutualBranchReadout.minorValueAt {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {n : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j)
    (injective : Function.Injective n.constant)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (source : Fin b.members.length)
    (rc : Closed (b.numUniverses+b.large.toNat) b.members[source].recursor.type)
    {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs hs is : List V)
    (prefixFit : FitsS (teleS m.M φ L.prefixVars.length (b.members[source].recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+b.members[i].ctors[j].numFields)
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type)
      (xs.take b.numParams ++ fs))
    {ds rawIndices : List ConLeche.Expr}
    (stored : (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams+b.members[i].ctors[j].numFields) = some (ds,
      ConLeche.Expr.mkAppN (.const (n.constant b.members[i].former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt b.members[i].ctors[j].numFields b.numParams ++ rawIndices)))
    (read : ∀ σ, rawIndices.map (eval m.M φ σ (pushList (xs.take b.numParams ++ fs) ConLeche.ρ₀)) = is)
    (M₀ : ConLeche.Name → List Nat → V)
    (transfer : ∀ info ∈ branch.infos, ∀ x ∈ info.argumentDomains ++ info.indices,
      ∀ (idx : Nat → Nat) (τ : Nat → V),
        eval M₀ φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) =
          eval m.M φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x))
    (count : hs.length = (branch.generated M₀ φ (xs.take b.numParams) fs).length)
    (hyps : ∀ (l : Nat) (h : V) (q : GenIh V), hs[l]? = some h →
      (branch.generated M₀ φ (xs.take b.numParams) fs)[l]? = some q →
      h ∈ˢ piTele q.tele (fun values => app (appList (xs.getD (b.numParams+q.t) empty) (q.is values)) (q.x values)))
    {k : Nat} (minorAt : L.prefixVars[k]? = some (family.constructorLayout i j).minor) :
    appList (xs.getD k empty) (fs ++ hs) ∈ˢ appList (xs.getD (b.numParams+i.val) empty)
      (is ++ [appList (m.M (n.constant b.members[i].ctors[j].index) ((familyFormals b.numUniverses).map φ))
        (xs.take b.numParams ++ fs)]) := by
  let ns := declarationNames n b.recFormals
  let r := branch.readout
  let cl := family.constructorLayout i j
  let ctor := b.members[i].ctors[j]
  let ps := xs.take b.numParams
  let ΓF := withTypes Γ b roles b.formers
  have pc : L.params.length = b.numParams := family.paramsCount
  -- Orders and lengths.
  have order : OrderedBinders L.prefixVars := (orderedOfLocals (family.memberAt source).recursor.localOrder).left.left
  have orderPF : OrderedBinders (L.prefixVars ++ cl.fields) := order.join r.fieldOrder
  have orderAll : OrderedBinders ((L.prefixVars ++ cl.fields) ++ cl.hyps) := by
    apply joinAbove orderPF r.minorShape.orderedHyps
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Nat.le_trans (memberFvbBound h) (Nat.le_max_right _ _)
    · exact Nat.le_trans (memberFvbBound h) (Nat.le_max_left _ _)
  have plen := prefixFit.length_eq
  have takeLen : ps.length = b.numParams := by
    simp only [ps,List.length_take,plen,← pc,L.prefixVars_eq,List.length_append]
    omega
  have len := ctorFit.length_eq
  rw [List.length_append,takeLen] at len
  have flen : fs.length = cl.fields.length := by rw [r.fieldCount]; exact Nat.add_left_cancel len
  have hypsInfos : branch.infos.map MutualCallInfo.hypothesis = cl.hyps := branch.hypotheses
  have hlen : hs.length = cl.hyps.length := by
    rw [count,← hypsInfos]; simp [MutualBranchReadout.generated]
  -- One valuation for the prefix, the fields and the hypotheses.
  obtain ⟨raw,all⟩ := placeArguments orderAll ((xs ++ fs) ++ hs) (by simp [plen,flen,hlen])
  simp only [argumentValues,List.map_append] at all
  obtain ⟨front,valH⟩ := List.append_inj all (by simp [plen,flen])
  obtain ⟨valP,valF⟩ := List.append_inj front (by simp [plen])
  change argumentValues raw L.prefixVars = xs at valP
  change argumentValues raw cl.fields = fs at valF
  change argumentValues raw cl.hyps = hs at valH
  have prefixList : xs = argumentValues raw L.params ++ argumentValues raw (L.motives ++ L.minors) := by
    simpa only [L.prefixVars_eq,argumentValues,List.map_append] using valP.symm
  have psize : (argumentValues raw L.params).length = b.numParams := by simp [argumentValues,pc]
  have pv : ps = argumentValues raw L.params := by
    simp only [ps]; rw [prefixList,List.take_left' psize]
  have args : argumentValues raw (L.params ++ cl.fields) = ps ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw L.params ++ argumentValues raw cl.fields = _
    rw [pv,valF]
  -- Members of the prefix and the fields.
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have former := (family.memberAt first).former
  have opened : Opens ann ΓF false 0 (family.memberLayout first).shifted
      (L.params ++ (family.memberLayout first).indices)
      ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
      (family.memberLayout first).terminal := by simpa [first] using former.telescope
  have formed := formedShift cc branch.certificate.formed r.shift n m staged φ
  have locs := (opened.sharedLocals m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    (formedShift (fc _ (List.getElem_mem first.isLt)) (family.formed _ (List.getElem_mem first.isLt))
      former.shift n m old φ)).take L.params.length
  rw [List.take_append_length] at locs
  have size := r.rawTelescope.rawMembers m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    formed (by simpa only [List.take_append_length] using locs) raw (fun _ z => False.elim z)
  have T := translatedShift b n emptyWorld.index r.shift
  have fieldMembers := size (by
    change FitsS (evalTele _ _ _ _ _ (term ns emptyWorld.index cl.shifted)) (argumentValues raw _)
    rw [T,List.length_append,pc,r.fieldCount,args]; exact ctorFit)
  have prefixMembers := family.readPrefix source n φ raw xs valP rc prefixFit
  -- The minor's position in the prefix.
  have minorShape := r.minorShape
  have inPre : cl.minor ∈ L.prefixVars := List.mem_of_getElem? minorAt
  have minorAt' := minorAt
  rw [minorShape.localExpr] at inPre minorAt'
  have atMinor : xs.getD k empty = raw cl.minorDepth := by
    rw [← valP,List.getD_eq_getElem?_getD]
    simp only [argumentValues,List.getElem?_map,minorAt',Option.map_some,Option.getD_some,localDepth]
    rfl
  have minorMem : raw cl.minorDepth ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id cl.minorType) :=
    prefixMembers _ inPre
  -- Each hypothesis value lies in its actual hypothesis type.
  have fieldsBound : arrayFvb cl.fields ≤ max (arrayFvb cl.fields) (arrayFvb L.prefixVars) := Nat.le_max_left _ _
  have psCount : ps.length = L.params.length := takeLen.trans pc.symm
  have rawFit : ∀ info ∈ branch.infos, FitsS (evalTele m.M φ ConLeche.σ₀ (L.params.length+info.position) ConLeche.ρ₀
      (term ns emptyWorld.index cl.shifted)) (ps ++ fs.take info.position) := by
    intro info mem
    have pos : info.position < ctor.numFields := by
      have := (List.getElem?_eq_some_iff.mp (branch.aligned info mem).1).1
      rw [r.fieldCount] at this; exact this
    have strip : ((term ns emptyWorld.index cl.shifted).stripPis (b.numParams+ctor.numFields)).isSome = true := by
      rw [T,← pc]
      change ((ctor.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
        (L.params.length+ctor.numFields)).isSome = true
      rw [r.stored]; rfl
    have full : FitsS (evalTele m.M φ ConLeche.σ₀ ((b.numParams+info.position)+(ctor.numFields-info.position))
        ConLeche.ρ₀ (term ns emptyWorld.index cl.shifted)) (ps ++ fs) := by
      rw [show (b.numParams+info.position)+(ctor.numFields-info.position) = b.numParams+ctor.numFields by omega,T]
      exact ctorFit
    have split := (fitsS_evalTele_split _ _ ConLeche.ρ₀ (ps ++ fs)
      (stripPis_mono strip (by omega)) full).1
    rw [List.take_append,takeLen,Nat.add_sub_cancel_left,List.take_of_length_le (by omega)] at split
    rw [pc]; exact split
  have motiveRead (t : Nat) (ht : t < b.members.length) (motive : Expr) (at_ : L.motives[t]? = some motive) :
      eval m.M φ raw ConLeche.ρ₀ (term ns id motive) = xs.getD (b.numParams+t) empty := by
    have same : motive = (family.memberLayout ⟨t,ht⟩).motive :=
      Option.some.inj (at_.symm.trans (family.motiveAt ⟨t,ht⟩))
    rw [family.motiveValues raw xs valP ⟨t,ht⟩,same]
    simp [term,MutualMemberLayout.motive]
  have hypMem : ∀ x ∈ cl.hyps, raw (localDepth x) ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id (localDomain x)) := by
    intro x hx
    rw [← hypsInfos] at hx
    obtain ⟨info,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp mem
    let info := branch.infos[l]
    have motiveIn : info.motive ∈ L.prefixVars := by
      show info.motive ∈ L.params ++ L.motives ++ L.minors
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? info.motiveAt))
    have motiveBound : info.motive.fvb ≤ max (arrayFvb cl.fields) (arrayFvb L.prefixVars) :=
      Nat.le_trans (memberFvbBound motiveIn) (Nat.le_max_right _ _)
    have value := info.hypothesisValue r.toMutualOpening injective rfl r.annotationAt rfl
      (branch.aligned _ mem).1 (branch.aligned _ mem).2.1 motiveBound fieldsBound m staged φ formed locs M₀
      (transfer _ mem) ps fs raw psCount args (rawFit _ mem)
    change raw info.hypothesisDepth ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id info.hypothesisType)
    rw [value]
    have ht : info.targetIndex < b.members.length := (List.getElem?_eq_some_iff.mp info.memberAt).1
    have atH : hs[l]? = some (raw info.hypothesisDepth) := by
      rw [← valH,← hypsInfos]; simp [argumentValues,MutualCallInfo.hypothesis,localDepth,hl,info]
    have atQ : (branch.generated M₀ φ ps fs)[l]? =
        some (info.generated r.toMutualOpening M₀ φ ps fs) := by
      simp [MutualBranchReadout.generated,hl,info]; rfl
    have h := hyps l _ _ atH atQ
    rw [motiveRead info.targetIndex ht info.motive info.motiveAt]
    exact h
  -- Read the minor.
  have fieldMem : ∀ x ∈ cl.fields, raw (localDepth x) ∈ˢ eval m.M φ raw ConLeche.ρ₀ (term ns id (localDomain x)) :=
    fun x hx => fieldMembers x (List.mem_append_right _ hx)
  have fit := minorShape.branchValues (orderedOfLocals r.fieldOrder) ns raw minorMem fieldMem hypMem
  have both : OrderedBinders (L.params ++ cl.fields) := orderedOfLocals r.order
  have readIdx := r.toMutualOpening.resultValues both (M := m.M) φ raw
    (by rw [pc]; exact stored)
  rw [args,read raw] at readIdx
  have readIdx' : cl.resultIndices.map (fun a => eval m.M φ raw ConLeche.ρ₀ (term ns id a)) = is := by
    rw [← readIdx,List.map_map]; rfl
  have motiveEval := motiveRead i i.isLt (family.memberLayout i).motive (family.motiveAt i)
  have target := readApplication (M := m.M) (φ := φ) b n raw ctor.index (L.params ++ cl.fields) both.locals
  rw [valF,valH,target,args] at fit
  rw [motiveEval,readIdx'] at fit
  rw [atMinor,appList_append (xs.getD (b.numParams+i.val) empty) is]
  exact fit

/-- The prefix read from the branch's own member recursor. -/
theorem MutualBranchReadout.minorValue {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {n : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j)
    (injective : Function.Injective n.constant)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type)
    {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs hs is : List V)
    (prefixFit : FitsS (teleS m.M φ L.prefixVars.length (b.members[i].recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+b.members[i].ctors[j].numFields)
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type)
      (xs.take b.numParams ++ fs))
    {ds rawIndices : List ConLeche.Expr}
    (stored : (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams+b.members[i].ctors[j].numFields) = some (ds,
      ConLeche.Expr.mkAppN (.const (n.constant b.members[i].former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt b.members[i].ctors[j].numFields b.numParams ++ rawIndices)))
    (read : ∀ σ, rawIndices.map (eval m.M φ σ (pushList (xs.take b.numParams ++ fs) ConLeche.ρ₀)) = is)
    (M₀ : ConLeche.Name → List Nat → V)
    (transfer : ∀ info ∈ branch.infos, ∀ x ∈ info.argumentDomains ++ info.indices,
      ∀ (idx : Nat → Nat) (τ : Nat → V),
        eval M₀ φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) =
          eval m.M φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x))
    (count : hs.length = (branch.generated M₀ φ (xs.take b.numParams) fs).length)
    (hyps : ∀ (l : Nat) (h : V) (q : GenIh V), hs[l]? = some h →
      (branch.generated M₀ φ (xs.take b.numParams) fs)[l]? = some q →
      h ∈ˢ piTele q.tele (fun values => app (appList (xs.getD (b.numParams+q.t) empty) (q.is values)) (q.x values)))
    {k : Nat} (minorAt : L.prefixVars[k]? = some (family.constructorLayout i j).minor) :
    appList (xs.getD k empty) (fs ++ hs) ∈ˢ appList (xs.getD (b.numParams+i.val) empty)
      (is ++ [appList (m.M (n.constant b.members[i].ctors[j].index) ((familyFormals b.numUniverses).map φ))
        (xs.take b.numParams ++ fs)]) :=
  branch.minorValueAt injective fc cc i rc m old staged φ xs fs hs is prefixFit ctorFit stored read M₀ transfer
    count hyps minorAt

end VLean.Core.Families
