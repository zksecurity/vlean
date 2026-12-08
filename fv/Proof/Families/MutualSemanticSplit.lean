import Proof.Families.MutualRuleShape
import Proof.Families.MutualBranch
import Proof.Families.MutualSplit
import Proof.Families.MutualMotive
import Proof.Families.MutualInstances
import Proof.Families.MutualShape
import Proof.Families.MutualBranchesCrest
import Proof.Families.MutualCallTransfer
import Proof.Families.MutualCarrierStage
import Proof.Families.RecursiveSemanticSplit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The constants available while the formers of a mutual block are
staged: the earlier ones and every member former. -/
def mutualSupport (E : ConLeche.Env) (names : Names) (b : Block) (c : Nat) : Prop :=
  (E.find? (names.constant c)).isSome = true ∨ ∃ member ∈ b.members, c = member.former.index

/-- The former stage reads only the earlier declarations and the formers.
Every opened constructor and recursive-field view stays there. -/
theorem MutualFamily.supportClosed {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (n : Names) {E : ConLeche.Env} (ag : Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none) :
    let K := mutualSupport E n b
    let F := withTypes Γ b roles b.formers
    Locality.Closed F.1 F.2 K ∧ (∀ c, HasType F c → K c) ∧ ∀ x ∈ L.params, Kept K x := by
  intro K F
  have present (i : Nat) (h : HasType Γ i) : (E.find? (n.constant i)).isSome = true := by
    obtain ⟨ar,T,q,hit⟩ := h
    obtain ⟨ci,found,_⟩ := ag.environment.typeLookup _ _ _ _ hit
    exact Option.isSome_iff_exists.mpr ⟨ci,found⟩
  have keptFormer (member : Member) (mem : member ∈ b.members) : Kept K member.former.type := by
    obtain ⟨u,T,check,_⟩ := family.formed member mem
    exact closedCheckKept (fun c h => Or.inl (present c h)) check (fc member mem).1
  have formerEntry (e : Entry) (mem : e ∈ b.formers) : ∃ member ∈ b.members, e.constant = member.former := by
    simp only [Block.formers,List.mem_map] at mem
    obtain ⟨⟨member,i⟩,hmem,rfl⟩ := mem
    exact ⟨member,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hmem),rfl⟩
  have cl : Locality.Closed F.1 F.2 K := by
    apply stageClosed owners closure present (fun _ h => Or.inl h) ?_ ordinary
      (fun e h => List.mem_append_left _ (List.mem_append_left _ h))
    intro e mem _
    obtain ⟨member,hm,eq⟩ := formerEntry e mem
    rw [eq]
    exact keptFormer member hm
  have typed (c : Nat) (h : HasType F c) : K c := by
    obtain ⟨ar,T,q,hit⟩ := h
    rcases hit with old | ⟨entry,atEntry,rfl,_,_⟩
    · exact Or.inl (present c ⟨ar,T,q,old⟩)
    · obtain ⟨member,hm,eq⟩ := formerEntry entry atEntry
      exact Or.inr ⟨member,hm,by rw [eq]⟩
  refine ⟨cl,typed,?_⟩
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have check := (family.memberAt first).former
  have opening : Opens ann (withTypes Γ b roles b.formers) false 0 (family.memberLayout first).shifted
      (L.params ++ (family.memberLayout first).indices)
      ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
      (family.memberLayout first).terminal := by simpa [first] using check.telescope
  have refs := (opening.references cl (plainKept check.shift
    (keptFormer _ (List.getElem_mem first.isLt))) (by simp)).1
  exact fun x mem => refs x (List.mem_append_left _ mem)

/-- The hypothesis and call readings of a mutual branch use the earlier
model on all constants that their block-free argument domains and indices
read. -/
theorem MutualBranchReadout.transfer {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {n : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family n i j)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    {E : ConLeche.Env} (ag : Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    {V : Type _} [ConLeche.SetTheory V] (M N : ConLeche.Name → List Nat → V)
    (agree : AgreeOn E M N) (literals : ∀ c ∈ ConLeche.litGuardNames, M c = N c)
    (φ : ConLeche.Name → Nat) :
    ∀ info ∈ branch.infos, ∀ x ∈ info.argumentDomains ++ info.indices,
      ∀ idx τ, eval M φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) =
        eval N φ τ ConLeche.ρ₀ (term (declarationNames n b.recFormals) idx x) := by
  obtain ⟨cl,typed,parameters⟩ := family.supportClosed fc n ag owners closure ordinary
  obtain ⟨u,T,check,_⟩ := branch.certificate.formed
  have ctorKept := closedCheckKept typed check cc.1
  have shifted := plainKept branch.readout.shift ctorKept
  intro info mem
  have alignment := branch.aligned info mem
  have domain := info.domainKept branch.readout.toMutualOpening rfl alignment.2.1 cl shifted parameters
  apply info.transfer cl domain n M N ?_ literals φ
  intro c key different
  rcases key with old | ⟨member,hm,same⟩
  · exact agree _ old
  · exact False.elim (different member hm same)

variable {V : Type _} [ConLeche.SetTheory V]

/-- The common parameters' local formation in any model agreeing with the
declarations, from the first former's fresh opening replayed before the
block. -/
theorem MutualFamily.parameterLocalsFrom {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n : Names} {E₀ : ConLeche.Env} (m₀ : EnvModel V E₀) (ag₀ : CoreSoundness.Agreements Γ.1 Γ.2 n E₀)
    (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E₀.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E₀.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) :
    ∀ φ, SharedLocals m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params := by
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  let ml := family.memberLayout first
  have check := (family.memberAt first).former
  obtain ⟨opening,_,_⟩ := family.replay fixed closed m₀ ag₀ owners scope fresh noRole first
  have op : Opens ann Γ false 0 ml.shifted (L.params ++ ml.indices)
      (ml.paramDomains ++ ml.indexDomains) ml.terminal := by simpa [first] using opening
  have mem := List.getElem_mem first.isLt
  have g := agreementsAtFormals (Γ := Γ) ag b.recFormals
  intro φ
  have locals := (op.sharedLocals m g (formedShift (closed _ mem) (family.formed _ mem) check.shift n m ag φ)).take
    L.params.length
  simpa only [List.take_append_length] using locals

/-- Read every binder annotation of member `i`'s former at the recursor's
level assignment. Later members share the first former's parameters. -/
theorem MutualFamily.annotatedMembersFrom {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n : Names} {E₀ : ConLeche.Env} (m₀ : EnvModel V E₀) (ag₀ : CoreSoundness.Agreements Γ.1 Γ.2 n E₀)
    (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E₀.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E₀.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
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
  obtain ⟨opening,ending,_⟩ := family.replay fixed closed m₀ ag₀ owners scope fresh noRole i
  obtain ⟨context,_⟩ := family.parameterEvidence fixed closed m₀ ag₀ owners scope fresh noRole
  have locals := family.parameterLocalsFrom fixed closed m₀ ag₀ owners scope fresh noRole m ag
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

/-- The motive of target member `i`, read from any member recursor's fitting
common prefix, sends every major of member `i` to the motive universe. -/
theorem MutualFamily.motiveAtPrefixFrom {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {n : Names} {E₀ : ConLeche.Env} (m₀ : EnvModel V E₀) (ag₀ : CoreSoundness.Agreements Γ.1 Γ.2 n E₀)
    (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E₀.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E₀.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (source target : Fin b.members.length)
    (recClosed : Closed (b.numUniverses+b.large.toNat) b.members[source].recursor.type)
    (φ : ConLeche.Name → Nat) (xs ys : List V) (ni : ys.length = (family.memberLayout target).indices.length)
    (fit : FitsS (teleS m.M φ L.prefixVars.length (b.members[source].recursor.translate n b.recFormals).type) xs) :
    let f := m.M (n.constant b.members[target].former.index) ((familyFormals b.numUniverses).map φ)
    let args := xs.take b.numParams ++ ys
    f ∈ˢ evalS m.M φ (b.members[target].former.translate n (familyFormals b.numUniverses)).type →
    SpineOk f args → appList f args ≠ pt →
    ∀ a, a ∈ˢ appList f args →
      appList (xs.getD (b.numParams + target.val) empty) (ys ++ [a]) ∈ˢ (univ (b.motiveUniverse n φ) : V) := by
  intro f args inType sp nonPt major hm
  let ns := declarationNames n b.recFormals
  let ml := family.memberLayout target
  have checked := (family.memberAt target).recursor
  have order : OrderedBinders (L.prefixVars ++ ml.indices) := (orderedOfLocals checked.localOrder).left
  have size : (xs ++ ys).length = (L.prefixVars ++ ml.indices).length := by
    simp [ni,fit.length_eq,ml]
  obtain ⟨σ,place⟩ := placeArguments order (xs ++ ys) size
  have place : argumentValues σ L.prefixVars ++ argumentValues σ ml.indices = xs ++ ys := by
    simpa only [argumentValues,List.map_append] using place
  have pLen : (argumentValues σ L.prefixVars).length = xs.length := by simp [argumentValues,fit.length_eq]
  have head : argumentValues σ L.prefixVars = xs := by
    have x := congrArg (List.take xs.length) place
    rw [List.take_left' pLen,List.take_append_length] at x
    exact x
  have tail : argumentValues σ ml.indices = ys := List.append_cancel_left (head ▸ place)
  have lps : (argumentValues σ L.params).length = b.numParams := by
    simp [argumentValues,family.paramsCount]
  have params : xs.take b.numParams = argumentValues σ L.params := by
    rw [← head,L.prefixVars_eq]
    simp only [argumentValues,List.map_append]
    exact List.take_left' lps
  have mot : xs.getD (b.numParams + target.val) empty = σ ml.motiveDepth :=
    family.motiveValues σ xs head target
  have spineValues : argumentValues σ (L.params ++ ml.indices) = args := by
    change argumentValues σ (L.params ++ ml.indices) = xs.take b.numParams ++ ys
    simp only [argumentValues,List.map_append] at params tail ⊢
    rw [← params,tail]
  have memberValues := family.annotatedMembersFrom fixed closed m₀ ag₀ owners scope fresh noRole m ag target φ σ f inType
    (spineValues.symm ▸ sp) (spineValues.symm ▸ nonPt)
  have motiveIn : ml.motive ∈ L.prefixVars := by
    rw [L.prefixVars_eq]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (family.motiveAt target)))
  have atM := family.readPrefix source n (M := m.M) φ σ xs head recClosed fit ml.motive motiveIn
  change σ ml.motiveDepth ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term ns id ml.motiveType) at atM
  have motiveOpened := reopenBinders (fun _ _ _ _ _ => id) checked.motiveShape ns id
  have opened := motiveOpened.applyValues σ ConLeche.ρ₀ (σ ml.motiveDepth) atM (by
    intro d A hit
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
    have realized := memberValues x (List.mem_append_right _ hx)
    have var := order.locals x (List.mem_append_right _ hx)
    rw [var] at eq
    simp only [term,id_eq,ConLeche.Expr.fvar.injEq] at eq
    exact eq.1 ▸ eq.2 ▸ realized)
  have majorType := readApplication (M := m.M) (φ := φ) b n σ b.members[target].former.index
    (L.params ++ ml.indices) (by
    intro a ha
    rcases List.mem_append.mp ha with hp | hi
    · exact order.locals a (List.mem_append_left _ (by rw [L.prefixVars_eq]; exact List.mem_append_left _ hp))
    · exact order.locals a (List.mem_append_right _ hi))
  change eval m.M φ σ ConLeche.ρ₀ (term ns id (apps (recursiveFamily b b.members[target]) (L.params ++ ml.indices))) =
    appList f _ at majorType
  change appList (σ ml.motiveDepth) ((ml.indices.map (term ns id)).map (eval m.M φ σ ConLeche.ρ₀)) ∈ˢ
    piV (eval m.M φ σ ConLeche.ρ₀ (term ns id (apps (recursiveFamily b b.members[target]) (L.params ++ ml.indices))))
      (fun _ => univ ((level ns (if b.large then .param 0 else .zero)).eval φ)) at opened
  have indexOrder : OrderedBinders ml.indices := by
    refine ⟨fun x hx => order.locals x (List.mem_append_right _ hx),?_⟩
    exact (List.pairwise_append.mp (by simpa only [List.map_append] using order.increasing)).2.1
  rw [argumentsEval ns σ _ _ indexOrder,tail,majorType,spineValues] at opened
  rw [mot,appList_append]
  have res := app_mem_piV opened hm
  cases flag : b.large <;> simpa [Block.motiveUniverse,flag,term,level,ConLeche.Level.eval] using res


/-- With a positive block level the result universe is never zero; without
large elimination the motive universe is zero. Either way no
subsingleton-elimination obligation remains for a mutual block. -/
theorem MutualFamily.noPropElimination {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (φ : ConLeche.Name → Nat) (wide : b.motiveUniverse n φ ≠ 0) :
    (family.shape n).resSort.eval φ ≠ 0 := by
  let ns := declarationNames n b.recFormals
  let ψ := restrictLv (familyFormals b.numUniverses) φ
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have large : b.large = true := by
    cases e : b.large <;> simp_all [Block.motiveUniverse]
  have pos : positive L.blockLevel = true := family.large.symm.trans large
  intro zero
  change (preparedLevel b n (family.memberLayout first).result).eval φ = 0 at zero
  unfold preparedLevel at zero
  rw [formalLevel_eval] at zero
  have eq : (level ns L.blockLevel).eval ψ = 0 :=
    ((family.memberAt first).former.sameLevel.eval ns ψ).symm.trans zero
  rw [readLevel] at eq
  have := positiveValue (fun i => ψ (ns.levelParam i)) L.blockLevel pos
  omega

/-- At every fitting spine of any member's admitted recursor type, the
recorded mutual fixed point supplies its major, every member's motive,
every constructor's minor, and the call condition. -/
theorem MutualFamily.semanticSplit {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (recClosed : ∀ i : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type)
    (n : Names) (injective : Function.Injective n.constant)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length), MutualBranchReadout family n i j)
    {E F : ConLeche.Env} (m₀ : EnvModel V E) (m : EnvModel V F)
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n F)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n F)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); Agreements G.1 G.2 n F)
    (formed : ∀ i : Fin b.members.length, let G := withTypes Γ b roles (b.formers ++ b.constructors)
      ∃ u, Core.Check G.1 G.2 b.members[i].recursor.type (.sort u))
    (isorts : List (List ConLeche.Level))
    (recorded : (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (foundFormers : ∀ i : Fin b.members.length, F.find? (n.constant b.members[i].former.index) = some
      (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) i b.recursive)))
    (foundCtors : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      F.find? (n.constant b.members[i].ctors[j].index) =
        some (.ctorInfo (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses))
          b.numParams b.members[i].ctors[j].numFields (n.constant b.members[i].former.index)))
    (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (base : OffBase E m₀.M) (cover : LfpCover m₀ [])
    (agree : AgreeOn E m₀.M m.M) (literals : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = m.M c)
    (φ : ConLeche.Name → Nat) :
    (mutualRecursorFamily m (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp recorded φ
      (mutualRecursorTypes b n) (b.motiveUniverse n φ) (mutualBranchCalls branches m₀.M φ)).Split := by
  let D := (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp
  let G := mutualRecursorFamily m D recorded φ (mutualRecursorTypes b n) (b.motiveUniverse n φ)
    (mutualBranchCalls branches m₀.M φ)
  let GR := withTypes Γ b roles (b.formers ++ b.constructors)
  have kD : D.k = b.members.length := mutualBlockData_k m₀.M b n (family.normalized n) (family.shape n).resSort isorts
  have prefixD : mutualRecursorPrefix D = b.recPrefix :=
    mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort m₀.M isorts
  have lpsD : D.lps = familyFormals b.numUniverses := family.shape_lps n
  have memberD (c : Nat) (hc : c < b.members.length) : D.member c = n.constant b.members[c].former.index :=
    family.shape_name n hc
  have nIdxD (c : Nat) (hc : c < b.members.length) : D.nIdx c = b.members[c].numIndices :=
    mutualBlockData_nIdx m₀.M b n (family.normalized n) (family.shape n).resSort isorts (List.getElem?_eq_getElem hc)
  have preLen : L.prefixVars.length = mutualRecursorPrefix D := family.prefixLength.trans prefixD.symm
  have crest := family.callCrest n branches fixed closed ctorClosed injective isorts m₀ initial owners closure
    fresh freshIndices noRole indexNames ordinary base cover φ
  -- every member's former value lies in its declared type
  have formerType (d : Nat) (hd : d < b.members.length) :
      m.M (D.member d) (D.lps.map φ) ∈ˢ evalS m.M φ
        (b.members[d].former.translate n (familyFormals b.numUniverses)).type := by
    have hdk : d < D.k := by rw [kD]; exact hd
    obtain ⟨other,caps,look,_,_,_,read,_⟩ := (m.lfp_ok D recorded).2.2.1 d hdk
    have ff := foundFormers ⟨d,hd⟩
    simp only [Fin.getElem_fin] at ff
    rw [memberD d hd,ff] at look
    obtain rfl := (ConLeche.ConstantInfo.indInfo.inj (Option.some.inj look)).1
    rw [read φ]
    exact m.member_mem_tower recorded hdk φ
  apply mutualRecursorSplit m D recorded φ (mutualRecursorTypes b n) _ _
  intro c hc xs major full
  have hcb : c < b.members.length := by rw [← kD]; exact hc
  let src : Fin b.members.length := ⟨c,hcb⟩
  let cv := b.members[c].recursor.translate n b.recFormals
  have typesAt : mutualRecursorTypes b n c = cv.type := by simp [mutualRecursorTypes,hcb,cv]
  rw [typesAt] at full
  let rP := mutualRecursorPrefix D
  obtain ⟨ds,body,hmajor⟩ := family.majorDomain src n
  have hmajor' : cv.type.stripPis (rP + D.nIdx c) = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (D.member c) (D.lps.map .param))
        (((List.range D.nP).map (fun j => .bvar (rP+D.nIdx c-1-j))) ++ ConLeche.structPsAt 0 (D.nIdx c))) body) := by
    rw [memberD c hcb,lpsD,nIdxD c hcb]
    simp only [rP,prefixD]
    exact hmajor
  obtain ⟨u,ck⟩ := formed src
  have checked : HasSort GR b.members[c].recursor.type u := ⟨_,ck,Or.inl rfl⟩
  have graded := checked.closedDenotation m (agreementsAtFormals (Γ := GR) ctors b.recFormals) (recClosed src) φ
  have len : xs.length = rP + D.nIdx c := by
    have := full.length_eq
    simp only [List.length_append,List.length_singleton] at this
    exact Nat.add_right_cancel this
  have strip : (cv.type.stripPis (rP + D.nIdx c)).isSome = true := by rw [hmajor']; rfl
  have atMajor := (fitsS_evalTele_split (rP + D.nIdx c) 1 ConLeche.ρ₀ (xs ++ [major]) strip full).1
  rw [List.take_left' len] at atMajor
  have enough : D.nP ≤ rP := by
    show D.nP ≤ mutualRecursorPrefix D
    unfold mutualRecursorPrefix
    omega
  have fitting := gradedIndexedMajor m (D := D) recorded hc (pre := rP) enough hmajor' φ ConLeche.σ₀ ConLeche.ρ₀
    xs graded.1 atMajor
  dsimp only at fitting
  let pre := xs.take rP
  let ps := pre.take D.nP
  have psEq : ps = xs.take D.nP := by simp [ps,pre,List.take_take,Nat.min_eq_left enough]
  have hp : FitsS (D.params φ) ps := psEq ▸ fitting.1
  have hi : FitsS (D.ids c φ ps) (xs.drop rP) := psEq ▸ fitting.2.1
  have hmaj := psEq ▸ (fitting.2.2 major).mp full
  have pfit : FitsS (teleS m.M φ L.prefixVars.length cv.type) pre := by
    have short := Rules.stripPis_mono strip (Nat.le_add_right ..)
    have h := (fitsS_evalTele_split rP (D.nIdx c) ConLeche.ρ₀ xs short atMajor).1
    rwa [preLen]
  refine ⟨hp,hi,hmaj,?_,?_,?_,?_⟩
  · intro d hd ys hy a ha
    have hdb : d < b.members.length := by rw [← kD]; exact hd
    let tgt : Fin b.members.length := ⟨d,hdb⟩
    have types := family.parameterTypes fixed closed m₀ initial owners closure fresh noRole isorts tgt φ
    have sp := indexedFormerInstance m recorded hd types hp hy
    have ni : ys.length = (family.memberLayout tgt).indices.length := by
      rw [hy.length_eq,nIdxD d hdb,(family.memberAt tgt).former.indexCount]
      rfl
    have motive := family.motiveAtPrefixFrom fixed closed m₀ initial owners closure fresh noRole m old src tgt
      (recClosed src) φ pre ys ni pfit
    dsimp only at motive
    rw [memberD d hdb,lpsD] at sp ha
    have inType := formerType d hdb
    rw [memberD d hdb,lpsD] at inType
    exact motive inType sp.1 sp.2 a ha
  · intro d hd j i fs atIndex hf hs count ih
    have hdb : d < b.members.length := by rw [← kD]; exact hd
    let tgt : Fin b.members.length := ⟨d,hdb⟩
    have hjb : j < b.members[d].ctors.length := by
      have := hf.1
      change j < (blkMem (family.shape n) d).ctors.length at this
      rwa [family.shape_ctorCount n hdb] at this
    let k : Fin b.members[tgt].ctors.length := ⟨j,hjb⟩
    let branch := branches tgt k
    obtain ⟨ds',ix,strip',fits,values⟩ := family.constructorInstance n m m₀.M isorts recorded foundCtors tgt k hp hf
    have listed : mutualBranchCalls branches m₀.M φ pre d j fs =
        branch.generated m₀.M φ (pre.take b.numParams) fs :=
      mutualBranchCalls_at branches m₀.M φ pre tgt k fs
    have transfer := branch.transfer closed (ctorClosed _ (List.getElem_mem hdb) _ (List.getElem_mem hjb))
      initial owners closure noRole m₀.M m.M agree literals φ
    have minorAt : L.prefixVars[mutualMinorOffset D d + j]? = some (family.constructorLayout tgt k).minor := by
      have off := mutualBlock_minorOffset b n (family.normalized n) (family.shape n).resSort m₀.M isorts d
        (Nat.le_of_lt hdb)
      change mutualMinorOffset D d = _ at off
      rw [off]
      exact family.minorAt tgt k
    have out := branch.minorValueAt injective closed (ctorClosed _ (List.getElem_mem hdb) _ (List.getElem_mem hjb))
      src (recClosed src) m old formers φ pre fs hs (projList (D.nIdx d) i) pfit fits strip' values m₀.M transfer
      (by rw [← listed]; exact count) ?_ minorAt
    · have nm : D.ctorName d j = n.constant b.members[d].ctors[j].index :=
        congrArg (·.1.name) (family.shape_ctor n hdb hjb)
      rw [nm,lpsD]
      exact out
    · intro l h q atHs atQ
      have callAt : q ∈ mutualBranchCalls branches m₀.M φ pre d j fs := by
        rw [listed]; exact List.mem_of_getElem? atQ
      have sized := lfpTuple_mem (D.w φ) D.N (D.idx φ (pre.take D.nP)) (D.Φ φ (pre.take D.nP))
      obtain ⟨target,_,callee,_,callValues,_⟩ := crest pre (D.carrier φ (pre.take D.nP)) sized
        (fun _ _ _ _ _ h => h) d hdb ⟨trivial,hp⟩ i atIndex j fs hf q callAt
      have targetD : q.t < D.k := by rw [kD]; exact target
      have hypothesis := ih l q h (by rw [listed]; exact atQ) atHs
      have same : piTele q.tele (fun bs => G.F pre q.t (G.C.tupOf q.t (q.is bs)) (q.x bs)) =
          piTele q.tele (fun bs => app (appList (pre.getD (b.numParams+q.t) empty) (q.is bs)) (q.x bs)) := by
        apply piTele_congr
        intro bs fit
        have indexFit := (callValues bs fit).1
        rw [GenFam.F,TgtCls.projList_tupOf G.ok targetD ⟨trivial,hp⟩ indexFit]
        change appList (pre.getD (D.nP+q.t) empty) (q.is bs ++ [q.x bs]) = _
        rw [appList_append]; rfl
      rwa [same] at hypothesis
  · intro wide prop
    exact False.elim (family.noPropElimination n φ wide prop)
  · have here := crest pre
    rw [← kD] at here
    exact here

end VLean.Core.Families
