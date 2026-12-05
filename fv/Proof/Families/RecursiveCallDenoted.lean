import Proof.Families.RecursiveClosedTyping
import Proof.Families.RecursivePrefixRead
import Proof.Families.DirectRecursiveBody

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

theorem arrayFvbLe {k : Nat} : ∀ {xs : List Expr}, (∀ x ∈ xs, x.fvb ≤ k) → arrayFvb xs ≤ k
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    change max x.fvb (arrayFvb xs) ≤ k
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self,arrayFvbLe fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- Later binders of an ordered telescope lie above its earlier ones. -/
theorem orderedLaterAbove {xs ys : List Expr} (h : OrderedBinders (xs ++ ys)) :
    ∀ y ∈ ys, arrayFvb xs ≤ localDepth y := by
  intro y hy
  apply arrayFvbLe
  intro x hx
  have lt : localDepth x < localDepth y := by
    have pw := h.increasing
    rw [List.map_append,List.pairwise_append] at pw
    exact pw.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
  rw [h.locals x (List.mem_append_left _ hx)]
  simp only [Expr.fvb,localDepth] at lt ⊢
  omega

private theorem opensAppend {xs ys : List ConLeche.Expr} {a b t : ConLeche.Expr} (h : OpensAs xs a b) (g : OpensAs ys b t) :
    OpensAs (xs ++ ys) a t := by
  induction h with
  | nil => exact g
  | cons _ ih => exact .cons (ih g)

variable {V : Type _} [ConLeche.SetTheory V]

/-- Assign values to locals in order. -/
def assignLocals (σ : Nat → V) : List Expr → List V → Nat → V
  | y :: ys, v :: vs => assignLocals (setF σ (localDepth y) v) ys vs
  | _, _ => σ

omit [ConLeche.SetTheory V] in
theorem assignLocalsOff (σ : Nat → V) : ∀ (ys : List Expr) (vs : List V) (l : Nat),
    (∀ y ∈ ys, localDepth y ≠ l) → assignLocals σ ys vs l = σ l
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: ys, v :: vs, l, off => by
    change assignLocals (setF σ (localDepth y) v) ys vs l = _
    rw [assignLocalsOff _ ys vs l (fun z hz => off z (List.mem_cons_of_mem _ hz))]
    simp [setF,Ne.symm (off y List.mem_cons_self)]

omit [ConLeche.SetTheory V] in
theorem assignLocalsValues (σ : Nat → V) : ∀ (ys : List Expr) (vs : List V),
    (ys.map localDepth).Nodup → vs.length = ys.length → argumentValues (assignLocals σ ys vs) ys = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, len => by simp at len
  | _ :: _, [], _, len => by simp at len
  | y :: ys, v :: vs, nodup, len => by
    simp only [List.map_cons,List.nodup_cons] at nodup
    change argumentValues (assignLocals (setF σ (localDepth y) v) ys vs) (y :: ys) = v :: vs
    change assignLocals (setF σ (localDepth y) v) ys vs (localDepth y) ::
      argumentValues (assignLocals (setF σ (localDepth y) v) ys vs) ys = v :: vs
    rw [assignLocalsValues _ ys vs nodup.2 (by simpa using len),
      assignLocalsOff _ ys vs _ (fun z hz same => nodup.1 (by rw [← same]; exact List.mem_map_of_mem hz))]
    simp [setF]

/-- The recursor at a well-typed prefix, applied to a spine on which the
prefix's motive is a proper application, applies along that spine and
lands in the motive's fibre. The indices and major fit because the
motive and the recursor share the index and major telescope. -/
theorem RecursiveFrame.recursorAtMotive {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (typed : WellDenoted M φ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (leafType : M (n.constant member.recursor.index) (b.recFormals.map φ) ∈ˢ
      evalS M φ (member.recursor.translate n b.recFormals).type)
    (υ : Nat → V) (members : BinderMembers (M := M) (φ := φ) υ ConLeche.ρ₀
      (o.prefixVars.map (term (declarationNames n b.recFormals) id)))
    (is : List V) (x : V) (count : is.length = o.indices.length)
    (spine : SpineOk (υ o.motiveDepth) (is ++ [x])) (proper : appList (υ o.motiveDepth) (is ++ [x]) ≠ pt) :
    let ns := declarationNames n b.recFormals
    let recApplied := apps (.const member.recursor.index (universes (b.numUniverses+b.large.toNat) 0)) o.prefixVars
    WellDenoted M φ υ ConLeche.ρ₀ (term ns id recApplied) ∧
      SpineOk (eval M φ υ ConLeche.ρ₀ (term ns id recApplied)) (is ++ [x]) ∧
      appList (eval M φ υ ConLeche.ρ₀ (term ns id recApplied)) (is ++ [x]) ∈ˢ appList (υ o.motiveDepth) (is ++ [x]) := by
  intro ns recApplied
  let leaf := M (n.constant member.recursor.index) (b.recFormals.map φ)
  let pre := o.prefixVars
  let major := Expr.fvar o.majorDepth o.majorType
  let rest := o.indices ++ [major]
  let hi := arrayFvb pre
  have shape := o.recursor
  have ordAll : OrderedBinders (pre ++ rest) := by
    have := orderedOfLocals shape.localOrder
    simpa [pre,rest,major,RecursiveFrame.prefixVars,RecursiveFrame.motive,RecursiveFrame.majorType,
      List.append_assoc] using this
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
  have openR : OpensAs ((pre ++ rest).map (term ns id)) (term ns id member.recursor.type)
      (term ns id (.app (apps o.motive o.indices) major)) := by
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
  have motiveHit : ConLeche.Expr.fvar o.motiveDepth (term ns id o.motiveType) ∈ pre.map (term ns id) :=
    List.mem_map_of_mem (f := term ns id) (show o.motive ∈ pre by simp [pre,RecursiveFrame.prefixVars])
  have motiveMem : υ' o.motiveDepth ∈ˢ eval M φ υ' ConLeche.ρ₀ (term ns id o.motiveType) :=
    preMembers _ _ motiveHit
  have openMotive := reopenBinders (fun _ _ _ _ _ => id) shape.motiveShape ns id
  have openMajor : OpensAs [ConLeche.Expr.fvar o.majorDepth (term ns id o.majorType)]
      (term ns id (.pi o.majorType (.sort (if b.large then .param 0 else .zero))))
      ((term ns id (.sort (if b.large then .param 0 else .zero))).instantiate1
        (.fvar o.majorDepth (term ns id o.majorType))) := .cons (.nil _)
  have openBoth : OpensAs (rest.map (term ns id)) (term ns id o.motiveType)
      ((term ns id (.sort (if b.large then .param 0 else .zero))).instantiate1
        (.fvar o.majorDepth (term ns id o.majorType))) := by
    simp only [rest,List.map_append,List.map_singleton]
    exact opensAppend openMotive openMajor
  have evalRest : (rest.map (term ns id)).map (eval M φ υ' ConLeche.ρ₀) = vals := by
    rw [argumentsEval ns υ' ConLeche.ρ₀ rest ordRest,restValues]
  have motiveAt : υ' o.motiveDepth = υ o.motiveDepth := keep _ (bound _ motiveHit)
  have restMembers := OpensAs.membersOfSpine openBoth υ' ConLeche.ρ₀ _ motiveMem
    (by rw [evalRest,motiveAt]; exact spine) (by rw [evalRest,motiveAt]; exact proper)
  -- the recursor along the prefix, the indices and the major
  have allMembers : BinderMembers (M := M) (φ := φ) υ' ConLeche.ρ₀ ((pre ++ rest).map (term ns id)) := by
    intro d A hit
    rw [List.map_append] at hit
    exact (List.mem_append.mp hit).elim (preMembers d A) (restMembers d A)
  rw [← List.map_append] at openR
  have wdAt := (WD_fvar_irrel closedT ConLeche.σ₀ υ' ConLeche.ρ₀).mp typed
  have leafAt : leaf ∈ˢ eval M φ υ' ConLeche.ρ₀ (term ns id member.recursor.type) := by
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
  have body : eval M φ υ' ConLeche.ρ₀ (term ns id (.app (apps o.motive o.indices) major)) =
      appList (υ o.motiveDepth) vals := by
    simp only [term,eval_app,apps]
    rw [RecursorProof.translateApps,eval_mkAppN_appList,argumentsEval ns υ' ConLeche.ρ₀ _ ordRest.left]
    change app (appList (υ' o.motiveDepth) _) (υ' o.majorDepth) = _
    have idx : argumentValues υ' o.indices = is := by
      have := restValues
      simp only [rest,argumentValues,List.map_append,List.map_singleton] at this
      exact (List.append_inj this (by simpa using count.symm)).1
    have maj : υ' o.majorDepth = x := by
      have := restValues
      simp only [rest,argumentValues,List.map_append,List.map_singleton] at this
      exact (List.cons.inj (List.append_inj this (by simpa using count.symm)).2).1
    rw [idx,maj,motiveAt,appList_append,appList_cons,appList_nil]
  change appList leaf (argumentValues υ pre ++ vals) ∈ˢ
    eval M φ υ' ConLeche.ρ₀ (term ns id (.app (apps o.motive o.indices) major)) at fullMem
  rw [body] at fullMem
  have applied : eval M φ υ ConLeche.ρ₀ (term ns id recApplied) = appList leaf (argumentValues υ pre) := by
    dsimp only [recApplied]
    rw [apps,RecursorProof.translateApps,eval_mkAppN_appList,argumentsEval ns υ _ _ ordPre]
    simp only [term,eval_const]
    rw [show (universes (b.numUniverses+b.large.toNat) 0).map (level ns) = b.recFormals.map .param from directRecFormals b n]
    simp only [List.map_map,Function.comp_def,ConLeche.Level.eval]
    rfl
  rw [SpineOk_append] at fullSpine
  refine ⟨?_,?_,?_⟩
  · dsimp only [recApplied]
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

/-- An actual recursive call is well-denoted and lies in its hypothesis
type wherever that type is a well-denoted type, given the recursor's
reading at every proper motive spine below the call's arguments. -/
theorem RecursiveCallInfo.denoted {ann Γ b member params depth motive recApplied}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied) (ns : Names)
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} (σ : Nat → V)
    (hypothesis : WellDenotedTy M φ σ ConLeche.ρ₀ (term ns id info.hypothesisType))
    (reads : ∀ υ : Nat → V, (∀ l, l < depth → υ l = σ l) → ∀ (is : List V) (x : V),
      is.length = info.indices.length →
      SpineOk (eval M φ υ ConLeche.ρ₀ (term ns id motive)) (is ++ [x]) →
      appList (eval M φ υ ConLeche.ρ₀ (term ns id motive)) (is ++ [x]) ≠ pt →
      WellDenoted M φ υ ConLeche.ρ₀ (term ns id recApplied) ∧
        SpineOk (eval M φ υ ConLeche.ρ₀ (term ns id recApplied)) (is ++ [x]) ∧
        appList (eval M φ υ ConLeche.ρ₀ (term ns id recApplied)) (is ++ [x]) ∈ˢ
          appList (eval M φ υ ConLeche.ρ₀ (term ns id motive)) (is ++ [x])) :
    WellDenoted M φ σ ConLeche.ρ₀ (term ns id info.call) ∧
      eval M φ σ ConLeche.ρ₀ (term ns id info.call) ∈ˢ eval M φ σ ConLeche.ρ₀ (term ns id info.hypothesisType) := by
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
