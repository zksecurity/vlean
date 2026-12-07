import Proof.Families.NestedRoseShadowCheck
import Proof.Families.NestedRoseRestore
import Proof.Families.NestedRosePublicModel
import Proof.Families.NestedPublicBridge

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested Core.Admission

abbrev listBlock := VLean.TermAdmission.UserListElimination.block
abbrev history := [Declaration.family listBlock]
abbrev actualRoles := Reserved.roles (canonical history)
abbrev actualAnnotations := Reserved.annotations (canonical history)
def after : Context := block.published (markPrivate compiler.before compiler.hidden) actualRoles
abbrev typedStage := block.staged (shadowChecking compiler shadow) actualRoles

private theorem newNames : NewNames history (.nested block) := by
  intro c hc d hd prev hp
  obtain rfl := List.mem_singleton.mp hd
  change c ∈ [_,_,_,_] at hc
  change prev ∈ [_,_,_,_] at hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc hp
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;> decide

private theorem freshSlots :
    let ids := block.original.entries.map (·.constant.index) ++
      block.auxiliary.map (·.constant.index) ++ compiler.hidden
    ids.Nodup ∧ ∀ i ∈ ids, compiler.before.1.slotPrivate i = false ∧
      ∀ u t q, ¬compiler.before.1.constType i u t q := by
  change ([4,5,6,7,8,9,10,11,12,13,14] : List Nat).Nodup ∧ ∀ i ∈
    ([4,5,6,7,8,9,10,11,12,13,14] : List Nat), compiler.before.1.slotPrivate i = false ∧ _
  refine ⟨by decide,?_⟩
  intro i hi
  have h : 4 ≤ i := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    omega
  refine ⟨?_,?_⟩
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rintro u t q (old | ⟨e,he,eq,_,_⟩)
    · exact old.elim
    · change e ∈ [_,_,_,_] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> change _ = i at eq <;> subst i <;> revert h <;> decide

private theorem restores : ∀ (i : Nat) s out keys, shadow.members[i]? = some s →
    block.recursors[i]? = some out → (ctorKeys block [copies])[i]? = some keys →
    RestoreRecord mapBack keys s out := by
  intro i s out keys hs ho hk
  rcases i with _ | _ | i
  · cases hs; cases ho; cases hk
    refine ⟨rfl,mainType,rfl,?_⟩
    intro j k item hj hi
    cases j with
    | zero => cases hj; cases hi; exact ⟨rfl,rfl,nodeRule⟩
    | succ j => simp [sRose] at hj
  · cases hs; cases ho; cases hk
    refine ⟨rfl,listType,rfl,?_⟩
    intro j k item hj hi
    rcases j with _ | _ | j
    · cases hj; cases hi; exact ⟨rfl,rfl,nilRule⟩
    · cases hj; cases hi; exact ⟨rfl,rfl,consRule⟩
    · simp [sChildren] at hj
  · simp [shadow] at hs

private theorem sourceTypes : ∀ r ∈ block.auxiliary, ∀ item ∈ r.rules,
    ∃ u t q, compiler.before.1.constType item.ctor u t q := by
  intro r hr item hi
  obtain rfl := List.mem_singleton.mp hr
  change item ∈ [_,_] at hi
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨_,_,_, VLean.TermAdmission.UserListElimination.typedNil⟩
  · exact ⟨_,_,_, VLean.TermAdmission.UserListElimination.typedCons⟩

-- Keep the component's public typing proofs separate from the structural
-- and mutual checks, including the private-seal bookkeeping.
structure PublicChecks : Prop where
  former : HasSort (block.columns (shadowChecking compiler shadow) actualRoles) (.sort one) (.succ one)
  recipe : ∃ t, Check typedStage.1 typedStage.2 children t
  ctor : ∃ t, Check typedStage.1 typedStage.2 (.pi children rose) t
  main : ∃ t, Check typedStage.1 typedStage.2 recType t
  aux : ∃ t, Check typedStage.1 typedStage.2 auxType t
  node : ∃ t, Check typedStage.1 typedStage.2 nodeRhs t
  nil : ∃ t, Check typedStage.1 typedStage.2 nilRhs t
  cons : ∃ t, Check typedStage.1 typedStage.2 consRhs t

private theorem formerIndependent : Occurs (.sort one) compiler.heads false := .occurs_leaf _ _ rfl

local macro "roseScope" : tactic => `(tactic|
  simp [ScopeClear, Compiler.privateSlot, compiler, hidden, children, rose, nodeHead,
    nilValue, consHead, copies, prefixDomains, recType, auxType, nodeRhs, nilRhs,
    consRhs, call, apps, VLean.TermAdmission.UserListElimination.before,
    VLean.TermAdmission.UserListElimination.roles, VLean.TermAdmission.UserListElimination.block,
    Example.ListFamily.blockAt, Example.ListFamily.memberAt, Example.ListFamily.nilCtorAt,
    Example.ListFamily.consCtorAt, published, withTypes, Entry.kind, Core.Admission.empty,
    Block.entries, Block.formers, Block.constructors, Block.recursors])

theorem certificateOfChecks (h : PublicChecks) :
    Certificate actualRoles actualAnnotations compiler block shadow Shadow.layout [copies] after := by
  refine {
    original := rfl
    originals := by decide
    nested := by decide
    shadowMembers := rfl
    hidden := rfl
    fresh := freshSlots
    publicNamesDistinct := by decide
    rootNames := ?_
    formerNames := ?_
    headers := ⟨rfl,rfl,rfl,rfl⟩
    compiled := ⟨_,scanRose,scanList⟩
    shadowCheck := Shadow.shadowField _ _ (Shadow.reservedAnnotationsNeZero _)
    shadowTypes := ?_
    shadowRecNames := ?_
    prefixOrder := ?_
    originalNames := ?_
    auxNames := ?_
    count := ⟨rfl,by decide⟩
    restored := restores
    sourceTypes := sourceTypes
    formers := ?_
    recipes := ?_
    constructors := ?_
    recursors := ?_
    publication := rfl }
  · constructor
    · intro e he
      change e ∈ [_,_,_,_] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [AllowsRoot,roseName]
    · intro e he
      change e ∈ [_,_,_,_,_,_,_] at he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [AllowsRoot,sRose,sChildren,sRoseName,sChildrenName]
  · constructor
    · intro m hm
      obtain rfl := List.mem_singleton.mp hm
      exact ⟨by decide,fun _ => ⟨one,rfl⟩⟩
    · intro m hm
      change m ∈ [sRose,sChildren] at hm
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl | rfl <;> exact ⟨by decide,fun _ => ⟨one,rfl⟩⟩
  · intro e he
    change e ∈ [_,_,_,_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Closed <;> decide
  · intro m hm
    change m ∈ [sRose,sChildren] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl <;> rfl
  · exact ⟨Example.TreeForest.localsAfter (by decide), Example.TreeForest.localsAfter (by decide)⟩
  · intro m hm
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨rfl,rfl⟩
  · intro i a first ha hf
    cases i with
    | zero => cases ha; cases hf; rfl
    | succ i => simp [block] at ha
  · intro m hm
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨formerIndependent,⟨rfl,rfl,by decide,trivial⟩,_,h.former⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨by roseScope,h.recipe⟩
  · intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨⟨rfl,rfl,by decide,by roseScope⟩,h.ctor⟩
  · intro r hr
    change r ∈ [_,_] at hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨⟨rfl,rfl,by decide,?_⟩,h.main,?_⟩
      · roseScope
      · intro item hi
        obtain rfl := List.mem_singleton.mp hi
        exact ⟨⟨rfl,rfl,by decide,by roseScope⟩,h.node⟩
    · refine ⟨⟨rfl,rfl,by decide,by roseScope⟩,h.aux,?_⟩
      intro item hi
      change item ∈ [_,_] at hi
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨⟨rfl,rfl,by decide,by roseScope⟩,h.nil⟩
      · exact ⟨⟨rfl,rfl,by decide,by roseScope⟩,h.cons⟩

theorem reachesOfChecks (h : PublicChecks) : Admits (.nested block :: history) after := by
  refine .nested VLean.TermAdmission.UserListElimination.reachesFamily rfl newNames ?_ ?_ (certificateOfChecks h)
  · intro e he
    change e ∈ [_,_,_,_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro c hc hp
    change c ∈ [_,_,_,_] at hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact (of_decide_eq_false (by decide) hp).elim

/-! The auxiliary iota equation selects the old list's nil constructor,
not the nil constructor of the private mutual block. -/

def nilBranch : Expr := apps consHead [.app nodeHead nilValue,nilValue]

def nilArguments : List Expr :=
  [.lam rose children, .lam children children, .lam children (.lam children nilValue),
    nilBranch, .lam rose (.lam children (.lam children (.lam children nilValue)))]

def auxCall : Expr := apps (.const 7 [one]) (nilArguments ++ [nilValue])

def nilRhsOne : Expr :=
  ([Expr.pi rose (.sort one), Expr.pi children (.sort one)] ++ prefixDomains.drop 2).foldr Expr.lam (.bvar 1)

private theorem nilInstantiation : LInstS nilRhs [one] nilRhsOne := by
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param

private def auxNilRow : RecursorRows.Row :=
  ⟨7,1,0,0,[one],[.zero],nilArguments,[],[],nilValue,nilValue,[rose],[],nilRhs,nilRhsOne⟩

private theorem auxRecData : after.1.recData 7 5 0 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

theorem auxNilItem : after.2.recItem 7 0 0 1 nilRhs :=
  .inr ⟨_,.tail _ (.head _),_,rfl,rfl,rfl,rfl,rfl⟩

private theorem auxConstType : after.1.constType 7 1 auxType 0 :=
  .inr ⟨rfl,_,.head _,rfl,rfl,rfl⟩

theorem auxNilFires : Red after.1 after.2 auxCall (apps nilRhsOne nilArguments) := by
  apply Recursive.deriveFull
  apply Recursive.FullRow.iota
  apply Recursive.IotaStep.red_iota _ _ auxNilRow
  · exact ⟨rfl,rfl,CoreSoundness.IotaWitness.spine 7 [one] (nilArguments ++ [nilValue]),auxRecData⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · intro h; cases h
  · exact CoreSoundness.IotaWitness.spine 1 [.zero] [rose]
  · exact ⟨rfl,rfl,by decide,auxNilItem,nilInstantiation,rfl⟩
  · left
    refine ⟨0,0,0,1,0,1,auxType,.app (.bvar 4) (.bvar 0),
      Example.ListFamily.formerType,.succ (.param 0),?_,?_,auxConstType,?_,?_,?_,.lp_succ _⟩
    · exact .inl (.inr ⟨_,.head _,_,rfl,rfl,rfl⟩)
    · exact .inl (.inr ⟨_,.head _,_,.head _,rfl,rfl,rfl⟩)
    · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
    · exact .inl (.inl VLean.TermAdmission.UserListElimination.typedFormer)
    · exact .pi_tail_step _ _ _ _ (.pi_tail_nil _)
  · exact ⟨rfl,rfl⟩

theorem auxNilReduces : Red after.1 after.2 auxCall nilBranch :=
  Recursive.baseFull (.red_trans _ _ _ auxNilFires
    (Recursive.betaChainRow (k := 4) rfl rfl) ⟨rfl,rfl⟩)

theorem translatedRecords : NestedPublicBridge.records block names = roseRecords := rfl

theorem publicInstallation : NestedPublicBridge.PublicInstallation block names listEnv := by
  refine ⟨roseShape,roseEnv,?_,?_⟩
  · rw [translatedRecords]
    exact roseRead
  · rw [translatedRecords]
    exact publicRun

open ConLeche in
attribute [local cbv_eval] Std.HashMap.getElem?_insert mkFEnv_find? mkFEnv_findTable?
  Expr.bvarB_eq Expr.fvarB_eq Std.HashMap.isEmpty_insert whnfCore_unfold whnf_unfold
  inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 5000000 in
private theorem storesRecords : (listRecords ++ roseRecords).all (fun c =>
    (roseEnv.find? c.name).map (·.toConstantVal) == some c.toConstantVal) = true := by cbv

private theorem typedRecord (i u q : Nat) (t : Expr) (h : after.1.constType i u t q) :
    ∃ c ∈ listRecords ++ roseRecords, c.name = names.constant i ∧
      c.toConstantVal.levelParams.length = u ∧
      c.toConstantVal.type = CoreSoundness.term
        (CoreSoundness.declarationNames names c.toConstantVal.levelParams) id t := by
  rcases h with ((old | ⟨e,he,rfl,rfl,rfl⟩) | ⟨e,he,rfl,rfl,rfl⟩) | ⟨_,r,hr,rfl,rfl,rfl⟩
  · exact old.elim
  · change e ∈ [_,_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_,.head _,rfl,rfl,rfl⟩
    · exact ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
    · exact ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
    · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  · change e ∈ [_,_,_] at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨_,List.mem_append_right _ (.head _),rfl,rfl,rfl⟩
    · exact ⟨_,List.mem_append_right _ (.tail _ (.head _)),rfl,rfl,rfl⟩
    · exact ⟨_,List.mem_append_right _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨_,List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _)))),rfl,rfl,rfl⟩

/-- The model of the translated public block gives a typed value to every
published slot, including both recursors, but does not publish the shadow. -/
theorem publishedTypes (V : Type _) [ConLeche.SetTheory V]
    (model : ConLeche.Model.EnvModel V roseEnv) :
    VLean.TermAdmission.PublishedTypes V after names roseEnv model := by
  intro i u t q hi
  obtain ⟨entry,he,name,len,type⟩ := typedRecord i u q t hi
  have st := beq_iff_eq.mp (List.all_eq_true.mp storesRecords entry he)
  cases hit : roseEnv.find? entry.name with
  | none => simp [hit] at st
  | some c =>
    have cv : c.toConstantVal = entry.toConstantVal := by simpa [hit] using st
    rw [← name]
    refine ⟨c,hit,cv ▸ len,cv ▸ type,?_⟩
    intro vs vsLen
    have mem := (model.const_ty _ _ hit vs (by rw [cv,len]; exact vsLen)).2
    rw [cv]
    rw [cv,type] at mem
    exact mem

end VLean.FamilySoundness.NestedRose
