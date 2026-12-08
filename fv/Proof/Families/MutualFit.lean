import Proof.Families.MutualMotive
import Proof.Families.MutualSpine
import Proof.Families.MutualInstances
import Proof.Families.MutualMotiveLevel
import Proof.Families.MutualRuleInputs
import Proof.Families.MutualRuleShape
import Proof.Families.MutualCallIndexFit
import Proof.Families.RecursiveFit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- Every former's opening replayed in the context before the block, with
its sort ending. These facts do not depend on any model; they are obtained
once from `MutualFamily.replay` at the stage where the block is fresh. -/
def MutualFamily.Replayed {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) : Prop :=
  ∀ i : Fin b.members.length,
    Opens ann Γ false (if i.val = 0 then 0 else L.params.length) (family.memberLayout i).shifted
      (L.params ++ (family.memberLayout i).indices)
      ((family.memberLayout i).paramDomains ++ (family.memberLayout i).indexDomains)
      (family.memberLayout i).terminal ∧
    Reduces Γ (family.memberLayout i).terminal (.sort (family.memberLayout i).result)

theorem MutualFamily.replayed {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none) : family.Replayed := by
  intro i
  obtain ⟨opening,ending,_⟩ := family.replay fixed closed m ag owners scope fresh noRole i
  exact ⟨opening,ending⟩

/-- `parameterEvidence` from replayed openings, in any model agreeing with
the context before the block. -/
theorem MutualFamily.parameterEvidenceOf {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (replayed : family.Replayed)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) :
    BinderContext (declarationNames n b.recFormals) emptyWorld L.params ∧
    ∀ φ, SharedLocals m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params := by
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  let ml := family.memberLayout first
  have check := (family.memberAt first).former
  obtain ⟨opening,_⟩ := replayed first
  have op : Opens ann Γ false 0 ml.shifted (L.params ++ ml.indices)
      (ml.paramDomains ++ ml.indexDomains) ml.terminal := by simpa [first] using opening
  have mem := List.getElem_mem first.isLt
  have formed (φ) := formedShift (closed _ mem) (family.formed _ mem) check.shift n m ag φ
  have g := agreementsAtFormals (Γ := Γ) ag b.recFormals
  constructor
  · have context := (op.binderContext m g emptyWorld (formed (fun _ => 0)).scope
      (formed (fun _ => 0)).frame).take L.params.length
    simpa only [List.take_append_length] using context
  · intro φ
    have locals := (op.sharedLocals m g (formed φ)).take L.params.length
    simpa only [List.take_append_length] using locals

theorem MutualFamily.annotatedMembersOf {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (replayed : family.Replayed)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (i : Fin b.members.length)
    (φ : ConLeche.Name → Nat) (σ : Nat → V) (f : V)
    (former : f ∈ˢ evalS m.M φ (b.members[i].former.translate n (familyFormals b.numUniverses)).type)
    (spine : SpineOk f (argumentValues σ (L.params ++ (family.memberLayout i).indices)))
    (nonPoint : appList f (argumentValues σ (L.params ++ (family.memberLayout i).indices)) ≠ pt) :
    ∀ x ∈ L.params ++ (family.memberLayout i).indices, σ (localDepth x) ∈ˢ eval m.M φ σ ConLeche.ρ₀
      (term (declarationNames n b.recFormals) id (localDomain x)) := by
  let ns := declarationNames n b.recFormals
  let ml := family.memberLayout i
  let xs := L.params ++ ml.indices
  let vars := binderDomains ns emptyWorld xs
  let T := ConLeche.closeTelescope vars 0 (.sort (level ns ml.result))
  have check := (family.memberAt i).former
  have mem := List.getElem_mem i.isLt
  obtain ⟨opening,ending⟩ := replayed i
  obtain ⟨context,locals⟩ := family.parameterEvidenceOf closed replayed m ag
  have prior : BinderContext ns emptyWorld (xs.take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [xs,List.take_append_length] using context
  have previous (ψ) : SharedLocals m.M ψ ns emptyWorld ConLeche.σ₀
      (xs.take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [xs,List.take_append_length] using locals ψ
  have cs {e e' : Expr} {us : List Level} (h : LInst e us e') : e'.fvb = e.fvb ∧ e'.lbr = e.lbr := by
    induction h <;> simp_all [Expr.fvb,Expr.lbr]
  have bounds := cs check.shift
  have fc := closed _ mem
  let formedOpen := formedShift fc (family.formed _ mem) check.shift n m ag
  have g := agreementsAtFormals (Γ := Γ) ag b.recFormals
  obtain ⟨⟨doms,raw⟩,read⟩ := normalizedFormerShared opening ending ns m g
    ⟨bounds.1.trans fc.1,bounds.2.trans fc.2.1⟩ (fun ψ => (formedOpen ψ).type) prior previous
  have stored : evalS m.M φ (term ns id ml.shifted) = evalS m.M φ T := read φ
  rw [translatedShift b n id check.shift] at stored
  have strip : (T.stripPis xs.length).isSome = true := by
    rw [show T.stripPis _ = _ from raw]; rfl
  have inType : f ∈ˢ piTele (evalTele m.M φ ConLeche.σ₀ xs.length ConLeche.ρ₀ T)
      (fun vals => eval m.M φ ConLeche.σ₀ (pushList vals ConLeche.ρ₀) (piBody xs.length T)) := by
    rw [← eval_piTele _ _ strip]
    change f ∈ˢ evalS m.M φ T
    rw [← stored]
    exact former
  have fit := fitsS_of_spineOk inType spine nonPoint (by simp [argumentValues,xs]; rfl)
  have bound : CloseOk ConLeche.closeTelescope 0 vars (.sort (level ns ml.result)) := by
    apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
    intro j a hit
    have shape := opening.domainFramesShared m g emptyWorld (formedOpen φ).scope (formedOpen φ).frame prior j a hit
    exact ⟨shape.1,shape.2.1⟩
  have length : vars.length = xs.length := opening.binderCount _ _
  have edit : HEq (evalTele m.M φ ConLeche.σ₀ xs.length ConLeche.ρ₀ T)
      (evalTele m.M φ ConLeche.σ₀ vars.length ConLeche.ρ₀ T) := by rw [length]
  have sem := evalTele_closeTelescope (M := m.M) (φ := φ) (σ := ConLeche.σ₀) ConLeche.ρ₀ vars bound
  have first := (edit.trans (heq_of_eq sem.1)).trans
    (opening.sharedAtFormerShared (M := m.M) (φ := φ) (σ := ConLeche.σ₀) (n := ns) (w := emptyWorld)).symm
  have localFit : FitsS (parameterTele m.M φ ns emptyWorld ConLeche.σ₀ xs) (argumentValues σ xs) := by
    rw [← eq_of_heq first]; exact fit
  exact (opening.sharedLocalsShared m g (formedOpen φ) (previous φ)).members σ (by intro i h; exact h.elim) localFit

theorem MutualFamily.indexArgumentsOf {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (replayed : family.Replayed)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 n E)
    (i : Fin b.members.length)
    (φ : ConLeche.Name → Nat) (xs ys : List V) (ni : ys.length = (family.memberLayout i).indices.length)
    (recClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type)
    (fit : FitsS (teleS m.M φ L.prefixVars.length (b.members[i].recursor.translate n b.recFormals).type) xs) :
    let f := m.M (n.constant b.members[i].former.index) ((familyFormals b.numUniverses).map φ)
    let args := xs.take b.numParams ++ ys
    f ∈ˢ evalS m.M φ (b.members[i].former.translate n (familyFormals b.numUniverses)).type →
    SpineOk f args → appList f args ≠ pt →
    FitsS (teleS m.M φ (L.prefixVars.length + (family.memberLayout i).indices.length)
      (b.members[i].recursor.translate n b.recFormals).type) (xs ++ ys) := by
  intro f args inType sp nonPt
  let ns := declarationNames n b.recFormals
  let T := (b.members[i].recursor.translate n b.recFormals).type
  let ml := family.memberLayout i
  let major := Expr.fvar ml.majorDepth (apps (recursiveFamily b b.members[i]) (L.params ++ ml.indices))
  have checked := (family.memberAt i).recursor
  have order : OrderedBinders (L.prefixVars ++ ml.indices) := (orderedOfLocals checked.localOrder).left
  have size : (xs ++ ys).length = (L.prefixVars ++ ml.indices).length := by simp [ni,fit.length_eq,ml]
  obtain ⟨σ,place⟩ := placeArguments order (xs ++ ys) size
  have together : argumentValues σ L.prefixVars ++ argumentValues σ ml.indices = xs ++ ys := by
    simpa only [argumentValues,List.map_append] using place
  have pLen : (argumentValues σ L.prefixVars).length = xs.length := by simp [argumentValues,fit.length_eq]
  have head : argumentValues σ L.prefixVars = xs := by
    have x := congrArg (List.take xs.length) together
    rw [List.take_left' pLen,List.take_append_length] at x
    exact x
  have tail : argumentValues σ ml.indices = ys := List.append_cancel_left (head ▸ together)
  have lps : (argumentValues σ L.params).length = b.numParams := by simp [argumentValues,family.paramsCount]
  have params : xs.take b.numParams = argumentValues σ L.params := by
    rw [← head,L.prefixVars_eq]
    simp only [argumentValues,List.map_append]
    exact List.take_left' lps
  have values : argumentValues σ (L.params ++ ml.indices) = args := by
    change argumentValues σ (L.params ++ ml.indices) = xs.take b.numParams ++ ys
    simp only [argumentValues,List.map_append] at params tail ⊢
    rw [← params,tail]
  have members := family.annotatedMembersOf closed replayed m ag i φ σ f inType
    (values.symm ▸ sp) (values.symm ▸ nonPt)
  have prefixMembers := family.readPrefix i n (M := m.M) φ σ xs head recClosed fit
  have typeRead := reopenBinders (fun _ _ _ _ _ => id) checked.typeShape ns id
  change OpensAs (((L.prefixVars ++ ml.indices) ++ [major]).map (term ns id)) T _ at typeRead
  rw [List.map_append] at typeRead
  obtain ⟨_,both⟩ := typeRead.first
  have hf := both.fitsValues (M := m.M) (φ := φ) σ ConLeche.ρ₀ (by
    intro k A hit
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp hit
    have av := order.locals a mem
    rw [av] at eq
    obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj eq
    exact (List.mem_append.mp mem).elim (prefixMembers a) (fun hi => members a (List.mem_append_right _ hi)))
  have noVar : T.hasFvar = false := translatedNoFvar ns recClosed.1
  rw [argumentsEval ns σ _ _ order,place,List.length_map,List.length_append,
    evalTele_fvar_irrel σ ConLeche.σ₀ _ _ noVar] at hf
  exact hf

theorem MutualFamily.parameterTypesOf {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (replayed : family.Replayed)
    {n : Names} {E : ConLeche.Env} (m : EnvModel V E) (ag : Agreements Γ.1 Γ.2 n E)
    (isorts : List (List ConLeche.Level)) (i : Fin b.members.length) (φ : ConLeche.Name → Nat) :
    TeleTy ((BlockData.ofRun m.M (family.shape n) isorts).toLfp.pars i φ) := by
  let ψ := restrictLv (familyFormals b.numUniverses) φ
  let ml := family.memberLayout i
  let xs := L.params ++ ml.indices
  have check := (family.memberAt i).former
  have mem := List.getElem_mem i.isLt
  obtain ⟨opening,_⟩ := replayed i
  obtain ⟨context,locals⟩ := family.parameterEvidenceOf closed replayed m ag
  have prior : BinderContext (declarationNames n b.recFormals) emptyWorld
      (xs.take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [xs,List.take_append_length] using context
  have eq := indexedPreparedParametersShared (w := ml.result) (closed _ mem) (family.formed _ mem) check.shift
    opening n m ag φ prior (locals ψ)
  have typed := teleTy_of_eq eq (locals ψ).teleTy
  change TeleTy (teleS m.M φ b.numParams (blkMem (family.shape n) i).cvT.type)
  rw [(family.shape_member n i).1,← family.paramsCount]
  exact typed

/-- The generated recursor of member `i` fits the stored rule of its
constructor `j`, inside the simultaneous family of every member. -/
theorem MutualFamily.ruleFit {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (replayed : family.Replayed) (n : Names)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (rc : Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type)
    {E C F : ConLeche.Env} (m : EnvModel V E) (mC : EnvModel V C) (isorts : List (List ConLeche.Level))
    (old : Agreements Γ.1 Γ.2 n E) (stagedOld : Agreements Γ.1 Γ.2 n C)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n C)
    (recorded : (BlockData.ofRun m.M (family.shape n) isorts).toLfp ∈ mC.lfpBlocks)
    (own : LfpOwn C (BlockData.ofRun m.M (family.shape n) isorts).toLfp)
    (types : Nat → ConLeche.Expr)
    (typeAt : types i = (b.members[i].recursor.translate n b.recFormals).type)
    (calls : (ConLeche.Name → Nat) → List V → Nat → Nat → List V → List (GenIh V))
    (split : ∀ ψ, (mutualRecursorFamily mC (BlockData.ofRun m.M (family.shape n) isorts).toLfp recorded ψ
      types (b.motiveUniverse n ψ) (calls ψ)).Split)
    (stored : C.find? (n.constant b.members[i].ctors[j].index) = some (.ctorInfo
      (b.members[i].ctors[j].translate n (familyFormals b.numUniverses)) b.numParams b.members[i].ctors[j].numFields
      (n.constant b.members[i].former.index)))
    (foundFormer : C.find? (n.constant b.members[i].former.index) = some
      (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) i b.recursive)))
    (resolved : (b.members[i].recursor.translate n b.recFormals).type.constsResolve C = true)
    (defined : (b.members[i].recursor.translate n b.recFormals).type.allLevelParamsDefined b.recFormals = true)
    (graded : ∀ ψ, WellDenoted mC.M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[i].recursor.translate n b.recFormals).type)
    (extended : EnvExtS C F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn C mC.M M)
    (φ : ConLeche.Name → Nat) : RecRuleFit F M φ (b.members[i].recursor.translate n b.recFormals)
      (b.recPrefix+b.members[i].numIndices) b.recPrefix (blockRule b n b.members[i].ctors[j]) := by
  let D := (BlockData.ofRun m.M (family.shape n) isorts).toLfp
  let cv := b.members[i].recursor.translate n b.recFormals
  let rl := blockRule b n b.members[i].ctors[j]
  let rP := mutualRecursorPrefix D
  let nI := D.nIdx i
  have hc : i.val < D.k := by change i.val < (family.shape n).k; rw [family.shape_k]; exact i.isLt
  have memAt : blkMem (family.shape n) i = _ := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort i
  have count : D.nctors i = b.members[i].ctors.length := by
    change (blkMem (family.shape n) i).ctors.length = _
    rw [memAt]; simp
  have ord : j.val < D.nctors i := by rw [count]; exact j.isLt
  have rp : b.recPrefix = rP := (mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort m.M isorts).symm
  have ni : nI = b.members[i].numIndices := by
    change (blkMem (family.shape n) i).nIdx = _
    rw [memAt]
  have plen : L.prefixVars.length = rP := family.prefixLength.trans rp
  have ctor : blkCtor (family.shape n) i j =
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses),b.members[i].ctors[j].numFields) :=
    mutualBlock_ctorAt b n (family.normalized n) (family.shape n).resSort i j
  have nm : rl.ctor = D.ctorName i j := (congrArg (·.1.name) ctor).symm
  have nf : rl.nfields = D.nF i j := (congrArg Prod.snd ctor).symm
  have lpsEq : D.lps = familyFormals b.numUniverses := family.shape_lps n
  have memberName : D.member i = n.constant b.members[i].former.index := by
    change (family.shape n).memberNames.getD i .anonymous = _
    rw [show (family.shape n).memberNames = blockFormerNames b n from mutualBlock_memberNames _ _ _ _]
    simp [blockFormerNames,List.getD_eq_getElem?_getD]
  have uq (q : ConLeche.Name) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    rw [lpsEq] at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have atCtor := mutualRuleConstructor mC D recorded types (b.motiveUniverse n) calls i hc extended ord nm nf
  have lev := mutualRuleLevels mC D recorded types (b.motiveUniverse n) calls cv i hc extended φ
    ord nm (by rfl : rl.fire = .plain) (lfpOwn_lps_nodup recorded own hc) uq
  have pars := (mutualRuleParameters mC D recorded types (b.motiveUniverse n) calls cv i M φ
    (by rfl : rl.fire = .plain)).1
  obtain ⟨ds,res⟩ := family.resultType i n
  obtain ⟨spaces,body,maj⟩ := family.majorDomain i n
  rw [rp,← ni] at res maj
  have spine := mutualRuleSpine mC D recorded types (b.motiveUniverse n) calls cv i hc typeAt agree resolved defined
    res φ
  have transport (k : Nat) (us : List ConLeche.Level) (len : us.length = cv.levelParams.length) :
      teleS M φ k (cv.type.instantiateLevelParams cv.levelParams us) =
      teleS mC.M (ConLeche.Level.assign cv.levelParams (lv φ us)) k cv.type := by
    rw [teleS_instLevels_assign len defined]
    exact (evalTele_congr_M agree k ConLeche.ρ₀ resolved).symm
  have h₁ : GenFit1 F M φ cv rP rl := by
    apply genFit1_of mC agree extended atCtor (recRuleLevelsS_plain rfl) lev
      (fun _ => recorded) (fun _ => own.ctorConcl) pars
    intro us hu xs _ fit
    rw [transport _ _ hu] at fit
    let ψ := ConLeche.Level.assign cv.levelParams (lv φ us)
    have c := family.constructorParameterFit closed i i j cc rc n mC stagedOld formers ψ xs
      (plen.symm ▸ fit)
    have findC : C.find? (D.ctorName i j) = some (.ctorInfo
        (b.members[i].ctors[j].translate n (familyFormals b.numUniverses)) D.nP (D.nF i j)
        (n.constant b.members[i].former.index)) := by rw [← nm,← nf]; exact stored
    exact (mC.lfp_ok D recorded).2.2.2.2.2.1 i hc j ord _ _ findC ψ _ c
  have back : GenBackL M (fun ψ => mutualRecursorFamily mC D recorded ψ types (b.motiveUniverse n ψ) (calls ψ))
      φ cv (rP+nI) rP i := by
    intro us hu xs ys x hlen fit live hi hx
    let ψ := ConLeche.Level.assign cv.levelParams (lv φ us)
    let ps := xs.take D.nP
    have hp : FitsS (D.params ψ) ps := live.2
    have hf := indexedFormerInstance mC recorded hc
      (family.parameterTypesOf closed replayed m old isorts i ψ) hp hi
    have htype := (mC.lfp_ok D recorded).2.2.1 i hc
    obtain ⟨other,caps,look,_,_,_,read,_⟩ := htype
    rw [memberName,foundFormer] at look
    obtain rfl := (ConLeche.ConstantInfo.indInfo.inj (Option.some.inj look)).1
    have tower := mC.member_mem_tower recorded hc ψ
    rw [memberName,lpsEq] at tower hf
    have inType : mC.M (n.constant b.members[i].former.index) ((familyFormals b.numUniverses).map ψ) ∈ˢ
        evalS mC.M ψ (b.members[i].former.translate n (familyFormals b.numUniverses)).type := by
      rw [read ψ]; exact tower
    rw [transport _ _ hu] at fit ⊢
    have both := family.indexArgumentsOf closed replayed mC stagedOld i ψ xs ys
      (hi.length_eq.trans (ni.trans (family.memberAt i).former.indexCount.symm)) rc (plen.symm ▸ fit)
      inType hf.1 hf.2
    rw [plen,(family.memberAt i).former.indexCount,← ni] at both
    have majD : (b.members[i].recursor.translate n b.recFormals).type.stripPis (rP + D.nIdx i) = some
        (spaces,.forallE (ConLeche.Expr.mkAppN (.const (D.member i) (D.lps.map .param))
          (((List.range D.nP).map (fun j => .bvar (rP+D.nIdx i-1-j))) ++ ConLeche.structPsAt 0 (D.nIdx i))) body) := by
      rw [memberName,lpsEq]; exact maj
    have extend := gradedIndexedMajor mC (D := D) recorded hc (pre := rP)
      (by dsimp only [rP,mutualRecursorPrefix]; omega)
      majD ψ ConLeche.σ₀ ConLeche.ρ₀ (xs ++ ys) (graded ψ) both
    apply (extend.2.2 x).mpr
    change xs.length = rP at hlen
    have enough : D.nP ≤ xs.length := by rw [hlen]; dsimp only [rP,mutualRecursorPrefix]; omega
    rw [List.take_append_of_le_length enough,List.drop_left' (show xs.length = rP from hlen)]
    exact hx
  rw [rp,← ni]
  apply genRecRuleFitL split hc spine (recRuleLevelsS_plain rfl) h₁
    (mutualRuleFit mC D recorded types (b.motiveUniverse n) calls cv i hc extended agree own φ ord nm nf rfl uq) back
  intro us len params indices rest body u peel tail level
  rw [Nat.add_sub_cancel_left] at tail level
  change (cv.type.instantiateLevelParams b.recFormals us).stripPis rP = _ at peel
  change rest.stripPis (nI + 1) = _ at tail
  change ConLeche.motiveLevel? params nI body = _ at level
  rw [← rp] at peel
  rw [ni] at tail level
  exact family.motiveLevel i n us φ len peel tail level

end VLean.Core.Families
