import Proof.TermAdmission.NaturalReplay
import Proof.TermAdmission.ListReplayShape

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (listName listNilName listConsName)
open Core.Families.Example

theorem freshFamilyAnnotations {prior Γ i} (history : Admits prior Γ) (fresh : Fresh Γ i) :
    Reserved.annotations (canonical prior) i = none := by
  cases found : canonical prior i with
  | none => simp [Reserved.annotations,found]
  | some n =>
    obtain ⟨arity,type,provider,hasType⟩ := (typeInHistory history i).mpr ⟨n,canonicalEntry found⟩
    exact (fresh arity type provider hasType).elim

structure ListCode (b : Block) (m : Member) (low high : Constructor) (n : Names) : Prop where
  universes : b.numUniverses = 1
  params : b.numParams = 1
  large : b.large = true
  recursive : b.recursive = true
  indices : m.numIndices = 0
  noK : m.isK = false
  zeroFields : low.numFields = 0
  consFields : high.numFields = 2
  former : (m.former.translate n (familyFormals b.numUniverses)).type = listFormerVal.type
  nilType : (low.translate n (familyFormals b.numUniverses)).type =
    (listCtor ListFamily.nilCtor).toConstantVal.type
  consType : (high.translate n (familyFormals b.numUniverses)).type =
    (listCtor ListFamily.consCtor).toConstantVal.type
  recType : (m.recursor.translate n b.recFormals).type = listRec.toConstantVal.type
  rules : m.ctors.map (blockRule b n) = ListFamily.member.ctors.map (blockRule ListFamily.block ListFamily.names)

theorem ListCode.records {b m low high n} (code : ListCode b m low high n)
    (one : b.members = [m]) (ctors : m.ctors = [low,high])
    (fn : n.constant m.former.index = listName) (ln : n.constant low.index = listNilName)
    (hn : n.constant high.index = listConsName) (rn : n.constant m.recursor.index = listName.str "rec") :
    replayFormer b m n = listFormer ∧
    (.ctorInfo (low.translate n (familyFormals b.numUniverses)) b.numParams low.numFields
      (n.constant m.former.index) : ConLeche.ConstantInfo) = listCtor ListFamily.nilCtor ∧
    (.ctorInfo (high.translate n (familyFormals b.numUniverses)) b.numParams high.numFields
      (n.constant m.former.index) : ConLeche.ConstantInfo) = listCtor ListFamily.consCtor ∧
    indexedRecursorInfo b m n = listRec := by
  have f : m.former.translate n (familyFormals b.numUniverses) = listFormerVal :=
    constantValEq fn (by rw [code.universes]; rfl) code.former
  have l : low.translate n (familyFormals b.numUniverses) =
      (listCtor ListFamily.nilCtor).toConstantVal :=
    constantValEq ln (by rw [code.universes]; rfl) code.nilType
  have h : high.translate n (familyFormals b.numUniverses) =
      (listCtor ListFamily.consCtor).toConstantVal :=
    constantValEq hn (by rw [code.universes]; rfl) code.consType
  have recVal : m.recursor.translate n b.recFormals = listRec.toConstantVal :=
    constantValEq rn (by rw [Block.recFormals,code.large,code.universes]; rfl) code.recType
  have prefixCount : b.recPrefix = 4 := by
    simp [Block.recPrefix,Block.constructors,one,code.params,ctors,List.zipIdx]
  refine ⟨?_,?_,?_,?_⟩
  · unfold replayFormer replayShape singleBlock ConLeche.blockCapsAt ConLeche.BlockShape.memberNames
    rw [code.indices,ctors,code.params,code.recursive]
    simp only [List.map_cons,List.map_nil,List.getD_cons_zero]
    rw [f]
    change ConLeche.ConstantInfo.indInfo listFormerVal
      { all := [listName], nparams := 1, ctors := [n.constant low.index,n.constant high.index], neverZero := true } = _
    rw [ln,hn]; rfl
  · rw [l,code.params,code.zeroFields,fn]; rfl
  · rw [h,code.params,code.consFields,fn]; rfl
  · rw [indexedRecursorInfo,recVal,prefixCount,code.indices,code.noK,code.rules]; rfl

/-- Replay an admitted List against the checker-verified records in the
auxiliary environment. The family step supplies the raw recursor and its
ordinary iota comparands. -/
theorem replayListWith {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m low high base}
    (keep : Keeps env base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (one : b.members = [m]) (ctors : m.ctors = [low,high])
    (former : m.former.name = listName) (nilName : low.name = listNilName)
    (consName : high.name = listConsName) (recName : m.recursor.name = listName.str "rec")
    (generate : (∀ e ∈ b.entries, (auxiliaryNames xs base).constant e.constant.index = e.constant.name) →
      let n := auxiliaryNames xs base
      replayFormer b m n = listFormer ∧
      (.ctorInfo (low.translate n (familyFormals b.numUniverses)) b.numParams low.numFields
        (n.constant m.former.index) : ConLeche.ConstantInfo) = listCtor ListFamily.nilCtor ∧
      (.ctorInfo (high.translate n (familyFormals b.numUniverses)) b.numParams high.numFields
        (n.constant m.former.index) : ConLeche.ConstantInfo) = listCtor ListFamily.consCtor ∧
      indexedRecursorInfo b m n = listRec ∧ MajorReplay b m n) :
    Nonempty (s.Extension (.family b :: prior) Δ) := by
  let n := auxiliaryNames xs base
  have allowed (e : Entry) (he : e ∈ b.entries) : e.constant.name ∈ pinNames := by
    rw [entriesSingle one] at he
    simp only [memberEntries,ctors,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [pinNames,former,nilName,consName,recName]
  have named := reservedFamilyNames hist suffix step matched base (fun e he => extendedBasisName keep (namesStored (allowed e he)))
  obtain ⟨ft,lt,ht,rt,majors⟩ := generate named
  have fn : n.constant m.former.index = listName := (named _ (formerEntry one)).trans former
  have rn : n.constant m.recursor.index = listName.str "rec" := (named _ (recEntry one)).trans recName
  have cn {j : Nat} {c : Constructor} (atCtor : m.ctors[j]? = some c) : n.constant c.index = c.name :=
    named _ (List.mem_append_left b.recursors (List.mem_append_right b.formers (ctorEntryAt one atCtor)))
  have reads : FamilyReads b m n s.env := by
    refine ⟨?_,?_,?_⟩
    · rw [s.scope _ (fresh _ (formerEntry one)),fn,ft]; exact keep _ _ rfl
    · intro j
      have atCtor := List.getElem?_eq_getElem j.isLt
      have mem := List.mem_append_left b.recursors (List.mem_append_right b.formers (ctorEntryAt one atCtor))
      have vacant : Fresh Γ m.ctors[j].index := fresh _ mem
      rw [s.scope _ vacant]
      change base.find? (n.constant m.ctors[j].index) = _
      have key : n.constant m.ctors[j].index = m.ctors[j].name := cn atCtor
      rw [key]
      rcases j with ⟨(_ | _ | k),bound⟩
      · have eq : m.ctors[0] = low := by simp [ctors]
        rw [Fin.getElem_fin,eq,nilName,lt]; exact keep _ _ rfl
      · have eq : m.ctors[1] = high := by simp [ctors]
        rw [Fin.getElem_fin,eq,consName,ht]; exact keep _ _ rfl
      · simp [ctors] at bound; omega
    · rw [s.scope _ (fresh _ (recEntry one)),rn,rt]; exact keep _ _ rfl
  have distinct : (b.entries.map (·.constant.index)).Nodup := by cases step <;> assumption
  have pinned : PinnedNames (.family b :: prior) n := fun _ _ key keep =>
    historyNamesOnPrefix hist suffix _ key (List.mem_append_left _ keep)
  exact replayMatchedExtension s earlier fresh new matched step one distinct allowed named
    (.inr (by simp [ctors])) reads majors pinned

theorem replayListOfCode {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m base}
    (keep : Keeps env base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = listName)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (generate : ∀ m', b.members = [m'] → m'.former.name = listName → ∃ low high,
      b.numParams = 1 ∧ m'.ctors = [low,high] ∧ low.name = listNilName ∧ high.name = listConsName ∧
      (m'.recursor.name = m'.former.name.str "rec" →
      RecursiveMember (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
        (withColumns Γ b (Reserved.roles (canonical prior))) b m' →
      ∀ n : Names, (∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) → ListCode b m' low high n)) :
    Nonempty (s.Extension (.family b :: prior) Δ) := by
  cases step with
  | nonrecursive _ family _ _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | empty _ family _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | direct _ family _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | «mutual» _ family _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | directRecursive member' family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst member'
    obtain ⟨_,_,params,_⟩ := generate m family.single name
    exact Nat.noConfusion (params.symm.trans family.noParams)
  | recursive member' family idx decl recName types bodies =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst member'
    obtain ⟨low,high,_,ctors,nilName,consName,code⟩ := generate m family.single name
    have rName := recName.trans (congrArg (·.str "rec") name)
    apply replayListWith keep hist suffix s earlier fresh new (.recursive _ family idx decl recName types bodies)
      matched family.single ctors name nilName consName rName
    intro named
    let n := auxiliaryNames xs base
    have ctor {j : Nat} {c : Constructor} (h : m.ctors[j]? = some c) : n.constant c.index = c.name :=
      named _ (List.mem_append_left b.recursors (List.mem_append_right b.formers (ctorEntryAt family.single h)))
    have lo : n.constant low.index = listNilName := (ctor (j := 0) (by rw [ctors]; rfl)).trans nilName
    have hi : n.constant high.index = listConsName := (ctor (j := 1) (by rw [ctors]; rfl)).trans consName
    obtain ⟨ft,lt,ht,rt⟩ := (code recName family n named).records family.single ctors
      ((named _ (formerEntry family.single)).trans name) lo hi ((named _ (recEntry family.single)).trans rName)
    obtain ⟨frame⟩ := family.frame
    exact ⟨ft,lt,ht,rt,frame.comparands family.single n⟩

theorem replayListAtExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m base}
    (keep : Keeps env base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = listName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (s.Extension (.family b :: prior) Δ) := by
  apply replayListOfCode keep hist suffix s earlier fresh new step isRec member name matched
  intro m' one name'
  obtain ⟨low,high,idShape⟩ := ReservedListShape.listIdentity one name' new matched
  refine ⟨low,high,idShape.params,idShape.ctors,idShape.nilName,idShape.consName,?_⟩
  intro recName family n named
  have fFresh : Fresh Γ m'.former.index := fresh _ (formerEntry one)
  have fn : n.constant m'.former.index = listName := (named _ (formerEntry one)).trans name'
  have plain := freshFamilyAnnotations earlier fFresh
  have noValue (v q) : ¬ (withColumns Γ b (Reserved.roles (canonical prior))).1.constValue
      m'.former.index v q := by
    intro old
    obtain ⟨u,t,p,typed⟩ := (owned earlier).1.constValue _ _ _ old
    exact fFresh u t p typed
  obtain ⟨large,noK,indices,lf,hf,recType,lowRhs,highRhs⟩ := ReservedListShape.listShape family idShape
    (fun h => by rw [plain] at h; contradiction) noValue (ReservedListShape.formerKind one)
  have code := ReservedListShape.listCodeOfShape one idShape large indices noK lf hf recType lowRhs highRhs
    name' recName named
  refine ⟨idShape.universes,idShape.params,large,isRec,indices,noK,lf,hf,?_,?_,?_,code.recType,code.rules⟩
  · simp only [Constant.translate,idShape.former,idShape.universes]; rfl
  · simp only [Constant.translate,idShape.nilType,idShape.universes,
      ReservedListShape.nilTypeAt,term,declarationNames,fn]; rfl
  · simp only [Constant.translate,idShape.consType,idShape.universes,
      ReservedListShape.consTypeAt,term,declarationNames,fn]; rfl

theorem replayListExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a env) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = listName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (s.Extension (.family b :: prior) Δ) :=
  replayListAtExtension (fun _ _ h => h) hist suffix s earlier fresh new step isRec member name matched

end VLean.TermAdmission.SmallBasis
