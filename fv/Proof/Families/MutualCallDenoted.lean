import Proof.Families.RecursiveCallDenoted
import Proof.Families.MutualCallReadout

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

private theorem opensJoin {xs ys : List ConLeche.Expr} {a b t : ConLeche.Expr} (h : OpensAs xs a b) (g : OpensAs ys b t) :
    OpensAs (xs ++ ys) a t := by
  induction h with
  | nil => exact g
  | cons _ ih => exact .cons (ih g)

variable {V : Type _} [ConLeche.SetTheory V]

/-- The recursor of any member, applied to a well-typed prefix and then
along a spine on which that member's motive is a proper application,
applies along the spine and lands in the motive's fibre. Only the checked
recursor shape is read: the prefix may be the common prefix of a mutual
block, and the motive any of its slots. -/
theorem IndexedRecursorShape.recursorAtMotive {ΓR b m} {pre indices : List Expr}
    {motiveDepth majorDepth : Nat} {motiveType majorType : Expr}
    (shape : IndexedRecursorShape ΓR b m pre indices (.fvar motiveDepth motiveType)
      (.fvar majorDepth majorType) majorType motiveType)
    (motiveIn : Expr.fvar motiveDepth motiveType ∈ pre)
    (n : Names) (rc : Closed (b.numUniverses+b.large.toNat) m.recursor.type)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (typed : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (m.recursor.translate n b.recFormals).type)
    (leafType : M (n.constant m.recursor.index) (b.recFormals.map φ) ∈ˢ
      evalS M φ (m.recursor.translate n b.recFormals).type)
    (υ : Nat → V) (members : BinderMembers (M := M) (φ := φ) υ ConLeche.ρ₀
      (pre.map (term (declarationNames n b.recFormals) id)))
    (is : List V) (x : V) (count : is.length = indices.length)
    (spine : SpineOk (υ motiveDepth) (is ++ [x])) (proper : appList (υ motiveDepth) (is ++ [x]) ≠ pt) :
    let ns := declarationNames n b.recFormals
    let recApplied := apps (recursorHead b m) pre
    WellDenoted M φ υ ConLeche.ρ₀ (term ns id recApplied) ∧
      SpineOk (eval M φ υ ConLeche.ρ₀ (term ns id recApplied)) (is ++ [x]) ∧
      appList (eval M φ υ ConLeche.ρ₀ (term ns id recApplied)) (is ++ [x]) ∈ˢ appList (υ motiveDepth) (is ++ [x]) := by
  intro ns recApplied
  let leaf := M (n.constant m.recursor.index) (b.recFormals.map φ)
  let major := Expr.fvar majorDepth majorType
  let rest := indices ++ [major]
  let hi := arrayFvb pre
  have ordAll : OrderedBinders (pre ++ rest) := by
    have := orderedOfLocals shape.localOrder
    simpa [rest,major,List.append_assoc] using this
  have ordPre : OrderedBinders pre :=
    ⟨fun y hy => ordAll.locals y (List.mem_append_left _ hy),
      (List.pairwise_append.mp (List.map_append ▸ ordAll.increasing)).1⟩
  have ordRest : OrderedBinders rest :=
    ⟨fun y hy => ordAll.locals y (List.mem_append_right _ hy),
      (List.pairwise_append.mp (List.map_append ▸ ordAll.increasing)).2.1⟩
  have above := orderedLaterAbove ordAll
  let vals := is ++ [x]
  let υ' := assignLocals υ rest vals
  have restLen : vals.length = rest.length := by simp [vals,rest,count]
  have restValues : argumentValues υ' rest = vals :=
    assignLocalsValues υ rest vals (ordRest.increasing.imp Nat.ne_of_lt) restLen
  have keep (l : Nat) (lt : l < hi) : υ' l = υ l :=
    assignLocalsOff υ rest vals l (fun y hy same => by have := above y hy; omega)
  -- the opened recursor type and its prefix domains
  have openR : OpensAs ((pre ++ rest).map (term ns id)) (term ns id m.recursor.type)
      (term ns id (.app (apps (.fvar motiveDepth motiveType) indices) major)) := by
    have h := reopenBinders (fun _ _ _ _ _ => id) shape.typeShape ns id
    rw [List.append_assoc] at h
    exact h
  have closedT := translatedNoFvar ns rc.1
  have t0 := ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) closedT
  rw [List.map_append] at openR
  obtain ⟨_,po⟩ := openR.first
  have bound (y) (hy : y ∈ pre.map (term ns id)) : binderKey y < hi := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have size := memberFvbBound hz
    conv at size => lhs; arg 1; rw [ordPre.locals z hz]
    conv => lhs; arg 1; arg 3; rw [ordPre.locals z hz]
    exact size
  have domains := po.domainsBelow (ConLeche.Expr.fvarsBelow_mono (Nat.zero_le hi) t0.fvarsBelow) bound
  have preMembers : BinderMembers (M := M) (φ := φ) υ' ConLeche.ρ₀ (pre.map (term ns id)) := by
    intro d A hit
    have dlt : d < hi := bound _ hit
    rw [keep d dlt,eval_congr_σ (fun l lt => keep l lt) ConLeche.ρ₀ (domains d A hit)]
    exact members d A hit
  -- the motive's telescope shares the indices and major
  have motiveHit : ConLeche.Expr.fvar motiveDepth (term ns id motiveType) ∈ pre.map (term ns id) :=
    List.mem_map_of_mem (f := term ns id) motiveIn
  have motiveMem : υ' motiveDepth ∈ˢ eval M φ υ' ConLeche.ρ₀ (term ns id motiveType) :=
    preMembers _ _ motiveHit
  have openMotive := reopenBinders (fun _ _ _ _ _ => id) shape.motiveShape ns id
  have openMajor : OpensAs [ConLeche.Expr.fvar majorDepth (term ns id majorType)]
      (term ns id (.pi majorType (.sort (if b.large then .param 0 else .zero))))
      ((term ns id (.sort (if b.large then .param 0 else .zero))).instantiate1
        (.fvar majorDepth (term ns id majorType))) := .cons (.nil _)
  have openBoth : OpensAs (rest.map (term ns id)) (term ns id motiveType)
      ((term ns id (.sort (if b.large then .param 0 else .zero))).instantiate1
        (.fvar majorDepth (term ns id majorType))) := by
    simp only [rest,List.map_append,List.map_singleton]
    exact opensJoin openMotive openMajor
  have evalRest : (rest.map (term ns id)).map (eval M φ υ' ConLeche.ρ₀) = vals := by
    rw [argumentsEval ns υ' ConLeche.ρ₀ rest ordRest,restValues]
  have motiveAt : υ' motiveDepth = υ motiveDepth := keep _ (bound _ motiveHit)
  have restMembers := OpensAs.membersOfSpine openBoth υ' ConLeche.ρ₀ _ motiveMem
    (by rw [evalRest,motiveAt]; exact spine) (by rw [evalRest,motiveAt]; exact proper)
  -- the recursor along the prefix, the indices and the major
  have allMembers : BinderMembers (M := M) (φ := φ) υ' ConLeche.ρ₀ ((pre ++ rest).map (term ns id)) := by
    intro d A hit
    rw [List.map_append] at hit
    exact (List.mem_append.mp hit).elim (preMembers d A) (restMembers d A)
  rw [← List.map_append] at openR
  have wdAt := (WD_fvar_irrel closedT ConLeche.σ₀ υ' ConLeche.ρ₀).mp typed
  have leafAt : leaf ∈ˢ eval M φ υ' ConLeche.ρ₀ (term ns id m.recursor.type) := by
    rw [← eval_fvar_irrel closedT ConLeche.σ₀ υ' ConLeche.ρ₀]; exact leafType
  have fullSpine := OpensAs.spineOfMember openR υ' ConLeche.ρ₀ leaf wdAt leafAt allMembers
  have fullMem := openR.applyValues υ' ConLeche.ρ₀ leaf leafAt allMembers
  have preValues : argumentValues υ' pre = argumentValues υ pre := by
    simp only [argumentValues]
    apply List.map_congr_left
    intro y hy
    apply keep
    have := bound _ (List.mem_map_of_mem (f := term ns id) hy)
    rwa [ordPre.locals y hy] at this
  have allValues : ((pre ++ rest).map (term ns id)).map (eval M φ υ' ConLeche.ρ₀) =
      argumentValues υ pre ++ vals := by
    rw [argumentsEval ns υ' ConLeche.ρ₀ _ ordAll,argumentValues,List.map_append]
    change argumentValues υ' pre ++ argumentValues υ' rest = _
    rw [preValues,restValues]
  rw [allValues] at fullSpine fullMem
  have body : eval M φ υ' ConLeche.ρ₀ (term ns id (.app (apps (.fvar motiveDepth motiveType) indices) major)) =
      appList (υ motiveDepth) vals := by
    simp only [term,eval_app,apps]
    rw [RecursorProof.translateApps,eval_mkAppN_appList,argumentsEval ns υ' ConLeche.ρ₀ _ ordRest.left]
    change app (appList (υ' motiveDepth) _) (υ' majorDepth) = _
    have idx : argumentValues υ' indices = is := by
      have := restValues
      simp only [rest,argumentValues,List.map_append,List.map_singleton] at this
      exact (List.append_inj this (by simpa using count.symm)).1
    have maj : υ' majorDepth = x := by
      have := restValues
      simp only [rest,argumentValues,List.map_append,List.map_singleton] at this
      exact (List.cons.inj (List.append_inj this (by simpa using count.symm)).2).1
    rw [idx,maj,motiveAt,appList_append,appList_cons,appList_nil]
  change appList leaf (argumentValues υ pre ++ vals) ∈ˢ
    eval M φ υ' ConLeche.ρ₀ (term ns id (.app (apps (.fvar motiveDepth motiveType) indices) major)) at fullMem
  rw [body] at fullMem
  have applied : eval M φ υ ConLeche.ρ₀ (term ns id recApplied) = appList leaf (argumentValues υ pre) := by
    dsimp only [recApplied,recursorHead]
    rw [apps,RecursorProof.translateApps,eval_mkAppN_appList,argumentsEval ns υ _ _ ordPre]
    simp only [term,eval_const]
    rw [show (universes (b.numUniverses+b.large.toNat) 0).map (level ns) = b.recFormals.map .param from directRecFormals b n]
    simp only [List.map_map,Function.comp_def,ConLeche.Level.eval]
    rfl
  rw [SpineOk_append] at fullSpine
  refine ⟨?_,?_,?_⟩
  · dsimp only [recApplied,recursorHead]
    rw [apps,RecursorProof.translateApps]
    apply WD_mkAppN_of_spineOk _ (by simp [term])
    · intro a ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      rw [ordPre.locals y hy]; simp [term]
    · simp only [term,eval_const]
      rw [argumentsEval ns υ _ _ ordPre,
        show (universes (b.numUniverses+b.large.toNat) 0).map (level ns) = b.recFormals.map .param from directRecFormals b n]
      simp only [List.map_map,Function.comp_def,ConLeche.Level.eval]
      exact fullSpine.1
  · rw [applied]; exact fullSpine.2
  · rw [applied,← appList_append]; exact fullMem

/-- An actual mutual recursive call is well-denoted and lies in its
hypothesis type wherever that type is a well-denoted type, given the
target recursor's reading at every proper spine of the target motive
below the call's arguments. -/
theorem MutualCallInfo.denoted {ann Γ b params prefixVars motives depth}
    (info : MutualCallInfo ann Γ b params prefixVars motives depth) (ns : Names)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (σ : Nat → V)
    (hypothesis : WellDenotedTy M φ σ ConLeche.ρ₀ (term ns id info.hypothesisType))
    (reads : ∀ υ : Nat → V, (∀ l, l < depth → υ l = σ l) → ∀ (is : List V) (x : V),
      is.length = info.indices.length →
      SpineOk (eval M φ υ ConLeche.ρ₀ (term ns id info.motive)) (is ++ [x]) →
      appList (eval M φ υ ConLeche.ρ₀ (term ns id info.motive)) (is ++ [x]) ≠ pt →
      let recApplied := apps (recursorHead b info.targetMember) prefixVars
      WellDenoted M φ υ ConLeche.ρ₀ (term ns id recApplied) ∧
        SpineOk (eval M φ υ ConLeche.ρ₀ (term ns id recApplied)) (is ++ [x]) ∧
        appList (eval M φ υ ConLeche.ρ₀ (term ns id recApplied)) (is ++ [x]) ∈ˢ
          appList (eval M φ υ ConLeche.ρ₀ (term ns id info.motive)) (is ++ [x])) :
    WellDenoted M φ σ ConLeche.ρ₀ (term ns id info.call) ∧
      eval M φ σ ConLeche.ρ₀ (term ns id info.call) ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id info.hypothesisType) := by
  let recApplied := apps (recursorHead b info.targetMember) prefixVars
  let motive := info.motive
  apply closedLambdaTyped ns info.hypothesisShape info.callShape σ hypothesis
  intro τ reach piTyped
  have agree := reach.agreesBelow (lo := depth) (fun d A hit => by
    have := localsAfterDepth info.view.order hit
    simpa [localDepth] using this)
  have split (h : Expr) : term ns id (.app (apps h info.indices) (apps info.field info.arguments)) =
      .app (ConLeche.Expr.mkAppN (term ns id h) (info.indices.map (term ns id)))
        (ConLeche.Expr.mkAppN (term ns id info.field) (info.arguments.map (term ns id))) := by
    simp only [term,apps]
    rw [RecursorProof.translateApps,RecursorProof.translateApps]
  change WellDenotedTy M φ τ ConLeche.ρ₀ (term ns id (.app (apps motive info.indices) (apps info.field info.arguments))) at piTyped
  change WellDenoted M φ τ ConLeche.ρ₀ (term ns id (.app (apps recApplied info.indices) (apps info.field info.arguments))) ∧
    eval M φ τ ConLeche.ρ₀ (term ns id (.app (apps recApplied info.indices) (apps info.field info.arguments))) ∈ˢ
      eval M φ τ ConLeche.ρ₀ (term ns id (.app (apps motive info.indices) (apps info.field info.arguments)))
  rw [split motive] at piTyped
  rw [split recApplied,split motive]
  obtain ⟨wdPi,tyPi⟩ := piTyped
  rw [WD_app] at wdPi
  obtain ⟨wdMotive,wdField,applies⟩ := wdPi
  obtain ⟨_,indexWD,motiveSpine⟩ := WD_mkAppN_parts _ wdMotive
  simp only [eval_app,eval_mkAppN_appList] at tyPi applies motiveSpine ⊢
  generalize hIs : (info.indices.map (term ns id)).map (eval M φ τ ConLeche.ρ₀) = is at *
  generalize hX : appList (eval M φ τ ConLeche.ρ₀ (term ns id info.field))
    ((info.arguments.map (term ns id)).map (eval M φ τ ConLeche.ρ₀)) = x at *
  have full : SpineOk (eval M φ τ ConLeche.ρ₀ (term ns id motive)) (is ++ [x]) := by
    rw [SpineOk_append]
    exact ⟨motiveSpine,applies,trivial⟩
  have proper : appList (eval M φ τ ConLeche.ρ₀ (term ns id motive)) (is ++ [x]) ≠ pt := by
    rw [appList_append,appList_cons,appList_nil]
    exact tyPi.ne_pt
  obtain ⟨wdRec,recSpine,recMem⟩ := reads τ agree is x (by rw [← hIs]; simp) full proper
  rw [SpineOk_append] at recSpine
  rw [appList_append,appList_cons,appList_nil,appList_append,appList_cons,appList_nil] at recMem
  refine ⟨?_,recMem⟩
  rw [WD_app]
  refine ⟨WD_mkAppN_of_spineOk _ wdRec indexWD (by rw [hIs]; exact recSpine.1),wdField,?_⟩
  rw [eval_mkAppN_appList,eval_mkAppN_appList,hIs,hX]
  exact recSpine.2.1

end VLean.Core.Families
