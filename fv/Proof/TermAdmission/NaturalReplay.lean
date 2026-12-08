import Proof.TermAdmission.EqualityReplay
import Proof.TermAdmission.NaturalReuse
import Proof.TermAdmission.NaturalGeneral
import Proof.Families.DirectComparands
import Proof.Families.RecursiveComparands

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (natName natZeroName natSuccName natA natI natZeroA natSuccA natRecA)
open Core.Families.Example

structure NaturalIdentity (b : Block) (m : Member) (z s : Constructor) : Prop where
  ctors : m.ctors = [z,s]
  universes : b.numUniverses = 0
  params : b.numParams = 0
  zeroName : z.name = natZeroName
  succName : s.name = natSuccName
  former : m.former.type = .sort (.succ .zero)
  zero : z.type = .const m.former.index []
  succ : s.type = .pi (.const m.former.index []) (.const m.former.index [])

private theorem naturalIdentity {prior b m}
    (one : b.members = [m]) (name : m.former.name = natName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ z s, NaturalIdentity b m z s := by
  obtain ⟨z,s,ctors,u,p,zn,sn,ft,zt,st⟩ := ReservedNatural.matchFields one name matched
  have noOld (i : Nat) (hit : canonical prior i = some natName) : False := by
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    exact new _ (List.mem_map_of_mem (formerEntry one)) _ hd _ hk name
  have raw (e : Expr)
      (read : Reserved.namedTerm (ReservedNatural.localNames (canonical prior) m) [] e = .const natName []) :
      e = .const m.former.index [] := by
    cases e <;> try contradiction
    case const c ls =>
      obtain ⟨key,lvs⟩ := ConLeche.Expr.const.inj read
      by_cases same : c = m.former.index
      · rw [same,List.map_eq_nil_iff.mp lvs]
      · change ((ReservedNatural.localNames (canonical prior) m c).getD .anonymous) = natName at key
        rw [ReservedNatural.localNames,ite_eq_right same] at key
        cases h : canonical prior c with
        | none => rw [h] at key; contradiction
        | some a =>
          rw [h] at key
          exact (noOld c (h.trans (congrArg some key))).elim
  have form : m.former.type = .sort (.succ .zero) := by
    generalize h : m.former.type = e at ft ⊢
    cases e <;> try contradiction
    case sort k => exact congrArg Expr.sort (ReservedNatural.sourceSort h (h.symm ▸ ft))
  have successor : s.type = .pi (.const m.former.index []) (.const m.former.index []) := by
    generalize s.type = e at st ⊢
    cases e <;> try contradiction
    case pi a d =>
      obtain ⟨ha,hd⟩ := ConLeche.Expr.forallE.inj st
      rw [raw a ha,raw d hd]
  exact ⟨z,s,ctors,u,p,zn,sn,form,raw _ zt,successor⟩

/-- Generated Nat recursor data, independent of which admission arm
checked it. Compare in the basis's positional universe namespace. -/
structure NaturalCode (b : Block) (m : Member) (z s : Constructor) (n : Names) : Prop where
  large : b.large = true
  noIndices : m.numIndices = 0
  noK : m.isK = false
  zeroFields : z.numFields = 0
  succFields : s.numFields = 1
  recType : (m.recursor.translate n b.recFormals).type =
    (natRecA.atLps [motiveFormal]).toConstantVal.type
  rules : m.ctors.map (blockRule b n) =
    Natural.member.ctors.map (blockRule Natural.block Natural.names)

theorem naturalReads {V : Type _} [ConLeche.SetTheory V] {prior Γ b m z s n a base}
    (keep : Keeps env base)
    (state : HistoryModel V prior Γ n a base)
    (one : b.members = [m]) (ctors : m.ctors = [z,s])
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (u : b.numUniverses = 0) (p : b.numParams = 0)
    (fn : n.constant m.former.index = natName)
    (zn : n.constant z.index = natZeroName) (sn : n.constant s.index = natSuccName)
    (rn : n.constant m.recursor.index = natName.str "rec")
    (ft : (m.former.translate n (familyFormals b.numUniverses)).type = natA.toConstantVal.type)
    (zt : (z.translate n (familyFormals b.numUniverses)).type = natZeroA.toConstantVal.type)
    (st : (s.translate n (familyFormals b.numUniverses)).type = natSuccA.toConstantVal.type)
    (code : NaturalCode b m z s n) :
    FamilyReads b m n state.env := by
  have f : m.former.translate n (familyFormals b.numUniverses) = natA.toConstantVal :=
    constantValEq fn (by rw [u]; rfl) ft
  have zero : .ctorInfo (z.translate n (familyFormals b.numUniverses)) b.numParams z.numFields
      (n.constant m.former.index) = natZeroA := by
    rw [constantValEq zn (by rw [u]; rfl) zt,p,code.zeroFields,fn]
    rfl
  have succ : .ctorInfo (s.translate n (familyFormals b.numUniverses)) b.numParams s.numFields
      (n.constant m.former.index) = natSuccA := by
    rw [constantValEq sn (by rw [u]; rfl) st,p,code.succFields,fn]
    rfl
  have former : replayFormer b m n = natI := by
    unfold replayFormer replayShape singleBlock ConLeche.blockCapsAt ConLeche.BlockShape.memberNames
    rw [code.noIndices,ctors,p]
    simp only [List.map_cons,List.map_nil,List.getD_cons_zero]
    rw [f]
    change ConLeche.ConstantInfo.indInfo natA.toConstantVal
      { all := [natName], ctors := [n.constant z.index,n.constant s.index], neverZero := true } = _
    rw [zn,sn]; rfl
  have recPrefix : b.recPrefix = 3 := by
    simp [Block.recPrefix,Block.constructors,one,p,ctors,List.zipIdx]
  have recVal : m.recursor.translate n b.recFormals = (natRecA.atLps [motiveFormal]).toConstantVal :=
    constantValEq rn (by rw [Block.recFormals,u,code.large]; rfl) code.recType
  have recursor : indexedRecursorInfo b m n = natRecA.atLps [motiveFormal] := by
    rw [indexedRecursorInfo,recVal,recPrefix,code.noIndices,code.noK,code.rules]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [state.scope _ (fresh _ (formerEntry one)),fn,former]; exact keep _ _ rfl
  · intro j
    have mem := List.mem_append_left b.recursors (List.mem_append_right b.formers
      (ctorEntryAt one (List.getElem?_eq_getElem j.isLt)))
    have vacant : Fresh Γ m.ctors[j].index := fresh _ mem
    rw [state.scope _ vacant]
    rcases j with ⟨(_ | _ | k),bound⟩
    · have h : m.ctors[0] = z := by simp [ctors]
      simp only [Fin.getElem_fin,h,zn,zero]; exact keep _ _ rfl
    · have h : m.ctors[1] = s := by simp [ctors]
      simp only [Fin.getElem_fin,h,sn,succ]; exact keep _ _ rfl
    · simp [ctors] at bound; omega
  · rw [state.scope _ (fresh _ (recEntry one)),rn,recursor]; exact keep _ _ rfl

theorem replayNatWithExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m base}
    (keep : Keeps env base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (state : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m]) (recName : m.recursor.name = m.former.name.str "rec")
    (name : m.former.name = natName)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (generate : (∀ e ∈ b.entries, (auxiliaryNames xs base).constant e.constant.index = e.constant.name) →
      ∀ z s, NaturalIdentity b m z s → NaturalCode b m z s (auxiliaryNames xs base) ∧ MajorReplay b m (auxiliaryNames xs base)) :
    Nonempty (state.Extension (.family b :: prior) Δ) := by
  let n := auxiliaryNames xs base
  obtain ⟨z,s,shape⟩ := naturalIdentity one name new matched
  have recPin := recName.trans (congrArg (·.str "rec") name)
  have allowed (e : Entry) (he : e ∈ b.entries) : e.constant.name ∈ pinNames := by
    rw [entriesSingle one] at he
    simp only [memberEntries,shape.ctors,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp only [pinNames,name,shape.zeroName,shape.succName,recPin,List.mem_cons,true_or,or_true]
  have named := reservedFamilyNames hist suffix step matched base (fun e he => extendedBasisName keep (namesStored (allowed e he)))
  obtain ⟨code,majors⟩ := generate named z s shape
  have fn : n.constant m.former.index = natName := (named _ (formerEntry one)).trans name
  have zn : n.constant z.index = natZeroName := (named _
    (List.mem_append_left b.recursors (List.mem_append_right b.formers
      (ctorEntryAt one (j := 0) (by rw [shape.ctors]; rfl))))).trans shape.zeroName
  have sn : n.constant s.index = natSuccName := (named _
    (List.mem_append_left b.recursors (List.mem_append_right b.formers
      (ctorEntryAt one (j := 1) (by rw [shape.ctors]; rfl))))).trans shape.succName
  have rn : n.constant m.recursor.index = natName.str "rec" := (named _ (recEntry one)).trans recPin
  have reads := naturalReads keep state one shape.ctors fresh shape.universes shape.params fn zn sn rn
    (by change term (declarationNames n _) id m.former.type = _; rw [shape.former]; rfl)
    (by change term (declarationNames n _) id z.type = _; rw [shape.zero]; exact congrArg (ConLeche.Expr.const · []) fn)
    (by change term (declarationNames n _) id s.type = _; rw [shape.succ]; exact
        congrArg (fun k => ConLeche.Expr.forallE (.const k []) (.const k [])) fn)
    code
  have distinct : (b.entries.map (·.constant.index)).Nodup := by cases step <;> assumption
  have pinned : PinnedNames (.family b :: prior) n := fun _ _ key keep =>
    historyNamesOnPrefix hist suffix _ key (List.mem_append_left _ keep)
  exact replayMatchedExtension state history fresh new matched step one distinct allowed named
    (.inr (by simp [shape.ctors])) reads majors pinned

theorem replayNatWith {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (state : HistoryModel V prior Γ (basisNames xs) a env) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m]) (recName : m.recursor.name = m.former.name.str "rec")
    (name : m.former.name = natName)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (generate : (∀ e ∈ b.entries, (basisNames xs).constant e.constant.index = e.constant.name) →
      ∀ z s, NaturalIdentity b m z s → NaturalCode b m z s (basisNames xs) ∧ MajorReplay b m (basisNames xs)) :
    Nonempty (HistoryModel V (.family b :: prior) Δ (basisNames xs) a env) :=
  HistoryModel.Extension.nonemptyAfter (replayNatWithExtension (fun _ _ h => h) hist suffix state history fresh new step one recName name matched generate)

theorem naturalCodeOfShape {b m z s n}
    (shape : ReservedNatural.Shape b m z s)
    (name : m.former.name = natName) (recName : m.recursor.name = m.former.name.str "rec")
    (named : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) :
    NaturalCode b m z s n :=
  let code := ReservedNatural.recursorSyntaxOfShape shape name recName named
  ⟨shape.large,shape.indices,shape.noK,shape.zeroFields,shape.succFields,code.1,code.2⟩

/-- Both recursive admission paths publish the same four basis records. -/
theorem replayNatAtExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m base}
    (keep : Keeps env base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (state : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = natName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (state.Extension (.family b :: prior) Δ) := by
  cases step with
  | nonrecursive _ family _ _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | empty _ family _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | direct _ family _ _ _ _ => exact Bool.noConfusion (isRec.symm.trans family.nonrecursive)
  | «mutual» _ family _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | directRecursive member' family idx decl recName types =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst member'
    apply replayNatWithExtension keep hist suffix state history fresh new
      (.directRecursive _ family idx decl recName types) family.single recName name matched
    intro named z s shape
    obtain ⟨z',s',data⟩ := ReservedNatural.shapeOfMatch family name matched
    obtain ⟨rfl,rfl⟩ := List.cons.inj (shape.ctors.symm.trans data.ctors) |>.imp_right List.singleton_inj.mp
    refine ⟨naturalCodeOfShape data name recName named,?_⟩
    obtain ⟨_,_,_,_,_,recursor,_⟩ := family.shape
    intro c us args major len bounded dom body hit
    rw [family.noIndices,Nat.add_zero] at len
    exact recursor.comparands family.single family.noParams _ c major len bounded hit
  | recursive member' family idx decl recName types bodies =>
    have same := List.mem_singleton.mp (family.single ▸ member)
    subst member'
    apply replayNatWithExtension keep hist suffix state history fresh new
      (.recursive _ family idx decl recName types bodies) family.single recName name matched
    intro named z s shape
    have noValue (v q) : ¬ (withColumns Γ b (Reserved.roles (canonical prior))).1.constValue
        m.former.index v q := by
      intro old
      obtain ⟨u,t,p,hit⟩ := (owned history).1.constValue _ _ _ old
      exact fresh _ (formerEntry family.single) u t p hit
    obtain ⟨large,noK,indices,zf,sf,ty,zr,sr⟩ := NaturalGeneral.naturalShape family
      shape.universes shape.former shape.ctors shape.zero shape.succ noValue
    have raw : ReservedNatural.Shape b m z s :=
      ⟨family.single,shape.ctors,shape.universes,shape.params,large,noK,indices,
        by simp [Block.recPrefix,Block.constructors,family.single,shape.params,shape.ctors,List.zipIdx],
        shape.former,shape.zero,shape.succ,zf,sf,shape.zeroName,shape.succName,ty,zr,sr⟩
    obtain ⟨frame⟩ := family.frame
    exact ⟨naturalCodeOfShape raw name recName named,frame.comparands family.single _⟩

theorem replayNatExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (state : HistoryModel V prior Γ (basisNames xs) a env) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = natName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (state.Extension (.family b :: prior) Δ) :=
  replayNatAtExtension (fun _ _ h => h) hist suffix state history fresh new step isRec member name matched

theorem replayNat {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (state : HistoryModel V prior Γ (basisNames xs) a env) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (isRec : b.recursive = true) (member : m ∈ b.members) (name : m.former.name = natName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (HistoryModel V (.family b :: prior) Δ (basisNames xs) a env) :=
  HistoryModel.Extension.nonemptyAfter (replayNatExtension hist suffix state history fresh new step isRec member name matched)

end VLean.TermAdmission.SmallBasis
