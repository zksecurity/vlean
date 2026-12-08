/- Or's identity occurs in the string cone. Its exact recursor and both
equations are recovered from the history's admissible family step. -/
import Proof.TermAdmission.CertificateIndexedReplay
import Proof.TermAdmission.OrReplayShape
import Proof.TermAdmission.CanonicalDefinition

set_option autoImplicit false
namespace VLean.TermAdmission.CertificateOr
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.Model
open ReservedOrShape
open SmallBasis (FamilyReads replayFormer replayShape)

def key : Name := .str .anonymous "Or"
def leftKey : Name := key.str "inl"
def rightKey : Name := key.str "inr"
def recKey : Name := key.str "rec"

private def refNames : Names :=
  ⟨fun i => match i with | 0 => key | 1 => leftKey | 2 => rightKey | _ => recKey, .num .anonymous⟩
private def leftCtor : Constructor := ⟨⟨1,leftKey,inlTypeAt 0⟩,1,inlRhsAt 0 1 2⟩
private def rightCtor : Constructor := ⟨⟨2,rightKey,inrTypeAt 0⟩,1,inrRhsAt 0 1 2⟩
private def refMember : Member :=
  ⟨⟨0,key,formerType⟩,0,[leftCtor,rightCtor],⟨3,recKey,recTypeAt 0 1 2⟩,false⟩
private def refBlock : Block := ⟨0,2,[refMember],false,false⟩

private def ctorInfo (c : Constructor) : ConstantInfo :=
  .ctorInfo (c.translate refNames []) 2 1 key

set_option maxRecDepth 100000 in
private theorem checkedFormer :
    CertificatePrelude.environment.find? key = some (replayFormer refBlock refMember refNames) := by decide
set_option maxRecDepth 100000 in
private theorem checkedLeft :
    CertificatePrelude.environment.find? leftKey = some (ctorInfo leftCtor) := by decide
set_option maxRecDepth 100000 in
private theorem checkedRight :
    CertificatePrelude.environment.find? rightKey = some (ctorInfo rightCtor) := by decide
set_option maxRecDepth 100000 in
private theorem checkedRecursor :
    CertificatePrelude.environment.find? recKey = some (indexedRecursorInfo refBlock refMember refNames) := by decide

private theorem recReads {E : Env} (keep : Keeps CertificatePrelude.environment E) :
    RecReads E.find? (indexedRecursorInfo refBlock refMember refNames) := by
  apply recReads_of_rules
  intro i r hit
  match i with
  | 0 =>
    have same : blockRule refBlock refNames leftCtor = r := Option.some.inj hit
    subst r
    exact ruleReadsB_of_firstReads (keep _ _ checkedLeft) (by decide)
  | 1 =>
    have same : blockRule refBlock refNames rightCtor = r := Option.some.inj hit
    subst r
    exact ruleReadsB_of_firstReads (keep _ _ checkedRight) (by decide)
  | i + 2 => contradiction

private theorem identityRecord : (Reserved.familyRecord key).orElse
    (fun _ => Reserved.generatedFamilies.lookup key) =
    some ⟨[],2,(key,formerC),[(leftKey,inlC key),(rightKey,inrC key)]⟩ := rfl

private structure Identity (prior : List Core.Admission.Declaration)
    (b : Block) (m : Member) (l r : Constructor) : Prop where
  ctors : m.ctors = [l,r]
  universes : b.numUniverses = 0
  params : b.numParams = 2
  leftName : l.name = leftKey
  rightName : r.name = rightKey
  formerType : Reserved.namedTerm (fun i => if i = m.former.index then some key else canonical prior i) []
    m.former.type = formerC
  leftType : Reserved.namedTerm (fun i => if i = m.former.index then some key else canonical prior i) []
    l.type = inlC key
  rightType : Reserved.namedTerm (fun i => if i = m.former.index then some key else canonical prior i) []
    r.type = inrC key

set_option maxRecDepth 100000 in
private theorem identity {prior b m} (one : b.members = [m]) (fk : m.former.name = key)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ l r, Identity prior b m l r := by
  simp only [Reserved.blockMatches,one,fk,identityRecord,Reserved.matchesType,Id.run_pure,List.length_cons,
    List.length_nil,Nat.zero_add,Bool.and_eq_true,beq_iff_eq] at matched
  have count : m.ctors.length = 2 := matched.1.2.symm
  obtain ⟨l,r,cs⟩ : ∃ l r, m.ctors = [l,r] := by
    cases hm : m.ctors with
    | nil => simp [hm] at count
    | cons l tail =>
      have isOne : tail.length = 1 := by rw [hm,List.length_cons] at count; omega
      obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp isOne
      exact ⟨l,r,rfl⟩
  have ct := matched.2
  rw [cs] at ct
  simp [beq_iff_eq] at ct
  exact ⟨l,r,cs,matched.1.1.2.1.2,matched.1.1.1.symm,ct.1.1.1,ct.2.1.1,
    matched.1.1.2.2,ct.1.2,ct.2.2⟩

private theorem source {prior b m l r n} {base : Env}
    (i : Identity prior b m l r) (one : b.members = [m]) (f : n.constant m.former.index = key)
    (baseCopy : Keeps CertificatePrelude.environment base)
    (noAnonymous : base.find? .anonymous = none)
    (named : ∀ j k, canonical prior j = some k → (base.find? k).isSome = true → n.constant j = k) :
    OrSource b m l r n key := by
  let h : Reserved.History := fun j => if j = m.former.index then some key else canonical prior j
  have seen (j : Nat) (k : Name) (hit : h j = some k) (live : (base.find? k).isSome = true) :
      n.constant j = k := by
    by_cases test : j = m.former.index
    · subst j
      exact f.trans (Option.some.inj (by simpa only [h,ite_true] using hit))
    · exact named j k (by simpa only [h,ite_eq_right test] using hit) live
  have same {e : Expr} {T : ConLeche.Expr} (val : Reserved.namedTerm h [] e = T)
      (resolved : T.constsResolve base = true) :
      term (declarationNames n (familyFormals b.numUniverses)) id e = T := by
    rw [i.universes]
    have live : (Reserved.namedTerm h [] e).constsResolve base = true := by rw [val]; exact resolved
    exact (sameTemplate noAnonymous seen [] e live).symm.trans val
  have found : (base.find? key).isSome = true := Option.isSome_iff_exists.mpr ⟨_,baseCopy _ _ checkedFormer⟩
  refine ⟨one,i.ctors,i.universes,i.params,f,same i.formerType rfl,same i.leftType ?_,same i.rightType ?_⟩
  all_goals simpa [inlC,inrC,corApp,cprop,ConLeche.Expr.constsResolve] using found

private theorem records {b m l r n} (src : OrSource b m l r n key)
    (sh : OrShape b m l r n key) (ln : n.constant l.index = leftKey)
    (rn : n.constant r.index = rightKey) (rec : n.constant m.recursor.index = recKey) :
    replayFormer b m n = replayFormer refBlock refMember refNames ∧
    ConstantInfo.ctorInfo (l.translate n (familyFormals b.numUniverses)) b.numParams l.numFields key = ctorInfo leftCtor ∧
    ConstantInfo.ctorInfo (r.translate n (familyFormals b.numUniverses)) b.numParams r.numFields key = ctorInfo rightCtor ∧
    indexedRecursorInfo b m n = indexedRecursorInfo refBlock refMember refNames := by
  have fv : m.former.translate n (familyFormals b.numUniverses) =
      refMember.former.translate refNames [] := by
    have ty := src.formerType
    unfold Constant.translate
    rw [src.former,ty,src.arity]
    rfl
  have lv : l.translate n (familyFormals b.numUniverses) = leftCtor.translate refNames [] := by
    have ty := src.inlType
    unfold Constant.translate
    rw [ln,ty,src.arity]
    rfl
  have rv : r.translate n (familyFormals b.numUniverses) = rightCtor.translate refNames [] := by
    have ty := src.inrType
    unfold Constant.translate
    rw [rn,ty,src.arity]
    rfl
  have lps : b.recFormals = [] := by simp [Block.recFormals,src.arity,sh.large,familyFormals]
  have rv' : m.recursor.translate n b.recFormals = refMember.recursor.translate refNames [] := by
    have ty := sh.type
    simp only [ln,rn] at ty
    change term (declarationNames n b.recFormals) id m.recursor.type = _ at ty
    unfold Constant.translate
    rw [rec,ty,lps]
    rfl
  have lp : blockRule b n l = blockRule refBlock refNames leftCtor := by
    unfold blockRule
    rw [ln,sh.inlFields,sh.inlBody,ln,rn]
    rfl
  have rp : blockRule b n r = blockRule refBlock refNames rightCtor := by
    unfold blockRule
    rw [rn,sh.inrFields,sh.inrBody,ln,rn]
    rfl
  have preCount : b.recPrefix = refBlock.recPrefix := by
    simp [Block.recPrefix,Block.constructors,src.members,src.ctors,src.params,refBlock,refMember]
  have ff : familyFormals 0 = [] := rfl
  refine ⟨?_,?_,?_,?_⟩
  · simp [replayFormer,replayShape,singleBlock,ConLeche.blockCapsAt,ConLeche.BlockShape.memberNames,
      fv,lv,rv,src.ctors,src.params,sh.indices,sh.recursive,sh.inlFields,sh.inrFields,refBlock,refMember,
      leftCtor,rightCtor,ff]
  · rw [lv,src.params,sh.inlFields]; rfl
  · rw [rv,src.params,sh.inrFields]; rfl
  · simp [indexedRecursorInfo,preCount,rv',sh.indices,sh.isK,src.ctors,lp,rp,refBlock,refMember]
    rfl

private theorem majors {roles ann Γ Δ b m l r n}
    (step : FamilyStep roles ann Γ b Δ) (src : OrSource b m l r n key) (sh : OrShape b m l r n key) :
    MajorReplay b m n := by
  cases step with
  | nonrecursive m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans src.members)
    subst m'
    obtain ⟨a⟩ := family.frame
    exact a.comparands src.members n
  | recursive _ family => exact Bool.noConfusion (family.recursive.symm.trans sh.recursive)
  | directRecursive _ family => exact Bool.noConfusion (family.recursive.symm.trans sh.recursive)
  | «mutual» _ family => have h := family.several; rw [src.members] at h; simp at h
  | empty m' family =>
    have eq : m' = m := List.singleton_inj.mp (family.single.symm.trans src.members)
    subst m'
    have h := family.noConstructors
    rw [src.ctors] at h
    contradiction
  | direct _ family => have h := family.noParams; rw [src.params] at h; contradiction

theorem replayAt {V : Type _} [ConLeche.SetTheory V] {base : Env} {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (SmallBasis.auxiliaryNames xs base) a base)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (one : b.members = [m]) (fk : m.former.name = key)
    (copy : Keeps CertificatePrelude.environment base) (keep : Keeps base s.env)
    (vacant : base.find? .anonymous = none) :
    let n := SmallBasis.auxiliaryNames xs base
    m.ctors.length ≠ 1 ∧ FamilyReads b m n s.env ∧ MajorReplay b m n ∧
      ∀ F, Keeps s.env F → RecReads F.find? (indexedRecursorInfo b m n) := by
  intro n
  obtain ⟨l,r,i⟩ := identity one fk matched
  have recName : m.recursor.name = recKey := by
    have name := SmallBasis.stepRecursorName step (one ▸ .head _ : m ∈ b.members)
    rw [name,fk]
    rfl
  have present (e : Entry) (mem : e ∈ b.entries) : (base.find? e.constant.name).isSome = true := by
    rcases singleEntries one mem with rfl | ⟨j,rfl⟩ | rfl
    · change (base.find? m.former.name).isSome = true
      rw [fk]
      exact Option.isSome_iff_exists.mpr ⟨_,copy _ _ checkedFormer⟩
    · change (base.find? m.ctors[j].name).isSome = true
      have jlt : j.val < 2 := by simpa [i.ctors] using j.isLt
      have index : j.val = 0 ∨ j.val = 1 := by omega
      rcases index with hj | hj
      · have eq : m.ctors[j] = l := by simp [i.ctors,hj]
        rw [eq,i.leftName]; exact Option.isSome_iff_exists.mpr ⟨_,copy _ _ checkedLeft⟩
      · have eq : m.ctors[j] = r := by simp [i.ctors,hj]
        rw [eq,i.rightName]; exact Option.isSome_iff_exists.mpr ⟨_,copy _ _ checkedRight⟩
    · change (base.find? m.recursor.name).isSome = true
      rw [recName]; exact Option.isSome_iff_exists.mpr ⟨_,copy _ _ checkedRecursor⟩
  have named := reservedFamilyNames hist suffix step matched base present
  have fKey : n.constant m.former.index = key := (named _ (formerEntry one)).trans fk
  have nameCtor (c : Constructor) (mem : c ∈ m.ctors) : n.constant c.index = c.name := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    exact named _ (List.mem_append_left b.recursors
      (List.mem_append_right b.formers (ctorEntryAt one hj)))
  have lKey : n.constant l.index = leftKey := (nameCtor l (by simp [i.ctors])).trans i.leftName
  have rKey : n.constant r.index = rightKey := (nameCtor r (by simp [i.ctors])).trans i.rightName
  have rk : n.constant m.recursor.index = recKey := (named _ (recEntry one)).trans recName
  have src := source i one fKey copy vacant
    (fun _ _ h live => historyNamesAtStored hist ((List.suffix_cons _ _).trans suffix) base h live)
  have shape := orOfStep step src (fun _ _ h => historyNamesInjective hist (base.consts.map ConstantInfo.name) h)
  obtain ⟨f,lEq,rEq,rInfo⟩ := records src shape lKey rKey rk
  refine ⟨by simp [i.ctors],⟨?_,?_,?_⟩,majors step src shape,?_⟩
  · rw [fKey,f]; exact keep _ _ (copy _ _ checkedFormer)
  · intro j
    have jlt : j.val < 2 := by simpa [i.ctors] using j.isLt
    have index : j.val = 0 ∨ j.val = 1 := by omega
    rcases index with hj | hj
    · have eq : m.ctors[j] = l := by simp [i.ctors,hj]
      rw [eq,lKey,fKey,lEq]; exact keep _ _ (copy _ _ checkedLeft)
    · have eq : m.ctors[j] = r := by simp [i.ctors,hj]
      rw [eq,rKey,fKey,rEq]; exact keep _ _ (copy _ _ checkedRight)
  · rw [rk,rInfo]; exact keep _ _ (copy _ _ checkedRecursor)
  · intro E keeps
    rw [rInfo]
    exact recReads (fun k ci hit => keeps k ci (keep k ci (copy k ci hit)))

end VLean.TermAdmission.CertificateOr
