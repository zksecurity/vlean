import Proof.TermAdmission.EqualityReplay
import Proof.Families.DirectComparands
import Proof.Families.DeterministicEnumeration

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (boolName boolTrueName boolFalseName)
open Core.Families.Example

private abbrev boolBlock := Enumeration.exampleBlock true
private abbrev boolMember := Enumeration.exampleMember true
private abbrev boolNames := ReservedBoolean.referenceNames

private theorem foundName {prior : List Declaration} {i : Nat} {k : ConLeche.Name}
    (hit : canonical prior i = some k) : ∃ d ∈ prior, (i,k) ∈ d.constants := by
  induction prior with
  | nil => contradiction
  | cons d rest ih =>
    unfold canonical at hit
    cases hx : d.constants.lookup i with
    | none =>
      obtain ⟨r,hr,hk⟩ := ih (by simpa only [hx] using hit)
      exact ⟨r,.tail _ hr,hk⟩
    | some name =>
      simp only [hx,Option.ite_none_right_eq_some,Option.some.injEq] at hit
      obtain ⟨l,r,append,_⟩ := List.lookup_eq_some_iff.mp hx
      exact ⟨d,.head _,hit.2 ▸ (append ▸ List.mem_append_right l (List.Mem.head r))⟩

private theorem oldNotBool {prior b m} (freshNames : NewNames prior (.family b))
    (one : b.members = [m]) (bool : m.former.name = boolName) (i : Nat) : canonical prior i ≠ some boolName := by
  intro hit
  obtain ⟨d,hd,hk⟩ := foundName hit
  have entry := formerEntry one
  have cur : (m.former.index,m.former.name) ∈ (Declaration.family b).constants := List.mem_map_of_mem entry
  exact freshNames _ cur _ hd _ hk bool

private structure BoolShape (b : Block) (m : Member) (n : Names) where
  low : Constructor
  high : Constructor
  ctors : m.ctors = [low,high]
  u : b.numUniverses = 0
  p : b.numParams = 0
  raw : m.former.type = .sort (.succ .zero)
  former : n.constant m.former.index = boolName
  ln : n.constant low.index = boolFalseName
  hn : n.constant high.index = boolTrueName
  lt : low.type = .const m.former.index []
  ht : high.type = .const m.former.index []

private theorem boolShape {prior : List Declaration} {b : Block} {m : Member} {n : Names}
    (one : b.members = [m]) (name : m.former.name = boolName) (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (named : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) : Nonempty (BoolShape b m n) := by
  obtain ⟨l,r,cs,u,p,ln,rn,ft,lt,rt⟩ := ReservedBoolean.matchFields one name matched
  have noOld := oldNotBool new one name
  have raw (t : Expr) (read : Reserved.namedTerm (ReservedBoolean.localNames (canonical prior) m) [] t =
      .const boolName []) : t = .const m.former.index [] := by
    cases t <;> try contradiction
    case const c ls =>
      obtain ⟨key,lvs⟩ := ConLeche.Expr.const.inj read
      have empty := List.map_eq_nil_iff.mp lvs
      by_cases eq : c = m.former.index
      · rw [eq,empty]
      · change ((ReservedBoolean.localNames (canonical prior) m c).getD .anonymous) = boolName at key
        rw [ReservedBoolean.localNames,if_neg eq] at key
        cases e : canonical prior c with
        | none => rw [e] at key; contradiction
        | some a =>
          rw [e] at key
          exact (noOld c (e.trans (congrArg some key))).elim
  have translatedFormer : m.former.type = .sort (.succ .zero) := by
    generalize h : m.former.type = e at ft ⊢
    cases e <;> try contradiction
    case sort k => exact congrArg Expr.sort (ReservedBoolean.sourceSort h (h.symm ▸ ft))
  have low := List.mem_append_left b.recursors (List.mem_append_right b.formers
    (ctorEntryAt one (j := 0) (by rw [cs]; rfl : m.ctors[0]? = some l)))
  have high := List.mem_append_left b.recursors (List.mem_append_right b.formers
    (ctorEntryAt one (j := 1) (by rw [cs]; rfl : m.ctors[1]? = some r)))
  exact ⟨⟨l,r,cs,u,p,translatedFormer,(named _ (formerEntry one)).trans name,
    (named _ low).trans ln,(named _ high).trans rn,raw _ lt,raw _ rt⟩⟩

private theorem BoolShape.formerType {b m n} (sh : BoolShape b m n) :
    (m.former.translate n (familyFormals b.numUniverses)).type = boolFormerVal.type := by
  change term (declarationNames n (familyFormals b.numUniverses)) id m.former.type = _
  rw [sh.raw]; rfl

private theorem BoolShape.ctorType {b m n} (sh : BoolShape b m n) {c : Constructor}
    (raw : c.type = .const m.former.index []) :
    (c.translate n (familyFormals b.numUniverses)).type = .const boolName [] := by
  change term (declarationNames n (familyFormals b.numUniverses)) id c.type = _
  rw [raw]; change ConLeche.Expr.const (n.constant m.former.index) [] = _
  rw [sh.former]

private theorem boolAnnotations {prior n i j} (pins : PinnedNames prior n)
    (name : n.constant i = boolNames.constant j) : Reserved.annotations (canonical prior) i = none := by
  have ref : boolNames.constant j ∉ ["optParam","autoParam","outParam","semiOutParam"].map (.str .anonymous ·) := by
    rcases j with _ | _ | _ | _ | j <;> simp [ReservedBoolean.referenceNames] <;> decide
  unfold Reserved.annotations
  cases hit : canonical prior i with
  | none => rfl
  | some k =>
    have off (mem : k ∈ ["optParam","autoParam","outParam","semiOutParam"].map (.str .anonymous ·)) : False := by
      have pin : k ∈ Reserved.protectedNames := by
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> decide
      exact ref ((pins _ _ hit pin).symm.trans name ▸ mem)
    change (if k = .str .anonymous "optParam" ∨ k = .str .anonymous "autoParam" then some 2
      else if k = .str .anonymous "outParam" ∨ k = .str .anonymous "semiOutParam" then some 1
      else none) = none
    split
    · rename_i h; rcases h with rfl | rfl <;> exact (off (by decide)).elim
    · split
      · rename_i h; rcases h with rfl | rfl <;> exact (off (by decide)).elim
      · rfl

private theorem indexedBoolCode {prior Γ b m n}
    (family : IndexedMember (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
      (withColumns Γ b (Reserved.roles (canonical prior))) b m)
    (sh : BoolShape b m n) (pinned : PinnedNames prior n)
    (typ : m.recursor.type.fvb = 0) (rhs : ∀ c ∈ m.ctors, c.rhs.fvb = 0) :
    ReservedBoolean.RecursorSyntax b m n := by
  obtain ⟨m',ref,_,_,_,_,refBodies⟩ := Enumeration.exampleAdmission true (fun _ _ => none) (fun _ => none) empty
  have isRef : m' = boolMember := List.singleton_inj.mp ref.single.symm
  subst m'
  refine family.nullaryDeterminism ref.toIndexed n boolNames (by rw [sh.ctors]; rfl)
    (by intro c mem; simp only [boolMember,Enumeration.exampleMember,List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl <;> rfl)
    (fun _ _ h => boolAnnotations pinned h) sh.u sh.p
    (by rw [sh.raw]; exact ⟨0,_,.pi_tail_nil _⟩) ⟨0,_,.pi_tail_nil _⟩ sh.former
    ?_ sh.formerType typ rfl rhs (fun c h => (refBodies c h).1)
  · intro j h h'
    rcases j with _ | _ | j
    · have he : m.ctors[0] = sh.low := by simp [sh.ctors]
      change n.constant _ = boolFalseName ∧ (_ : ConLeche.Expr) = .const boolName []
      simpa only [he] using And.intro sh.ln (sh.ctorType sh.lt)
    · have he : m.ctors[1] = sh.high := by simp [sh.ctors]
      change n.constant _ = boolTrueName ∧ (_ : ConLeche.Expr) = .const boolName []
      simpa only [he] using And.intro sh.hn (sh.ctorType sh.ht)
    · simp [sh.ctors] at h; omega

private theorem positiveAtSeed (u : Level) : positive u = decide (0 < value (fun _ => 0) u) := by
  induction u with
  | zero => rfl
  | param => rfl
  | succ a ih => simp [positive,value]
  | max a b ih kh =>
    have eq : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) ↔
      0 < value (fun _ => 0) a ∨ 0 < value (fun _ => 0) b := by omega
    simp [positive,value,ih,kh,eq,Bool.decide_or]
  | imax a b ih kh =>
    by_cases zero : value (fun _ => 0) b = 0
    · simp [positive,value,kh,zero]
    · have h : 0 < value (fun _ => 0) b := Nat.pos_of_ne_zero zero
      have pos : 0 < max (value (fun _ => 0) a) (value (fun _ => 0) b) := by omega
      simp [positive,value,kh,zero,h,pos]

private theorem indexedBoolFlags {roles ann Γ b m n} (family : IndexedMember roles ann Γ b m)
    (o : IndexedFrame roles ann Γ b m) (sh : BoolShape b m n) :
    m.numIndices = 0 ∧ b.large = true ∧ m.isK = false := by
  have spine : PiTail m.former.type 0 (.sort (.succ .zero)) := sh.raw ▸ .pi_tail_nil _
  have i := family.binderCount spine
  rw [sh.p,Nat.zero_add] at i
  obtain ⟨v,tail,sub⟩ := shiftTerminal spine o.former.shift
  have vv : v = .succ .zero := by
    cases sub with
    | linstl_skip => rfl
    | linstl_succ a a' _ sh => cases sh <;> rfl
  have result := (o.former.telescope.sortSpine tail o.former.resultSort).2
  have eval := o.former.sameLevel.eval n (fun _ => 0)
  rw [← result,vv,readLevel,readLevel] at eval
  have value : value (fun _ => 0) o.blockLevel = 1 := eval.symm
  have pos : positive o.blockLevel = true := by rw [positiveAtSeed,value]; rfl
  refine ⟨i,?_,?_⟩
  · rw [o.eliminates.large,pos]; rfl
  · rw [o.eliminates.isK,sh.ctors]; simp

private theorem boolReads {V : Type _} [ConLeche.SetTheory V] {prior Γ b n a m base}
    (keep : Keeps env base)
    (s : HistoryModel V prior Γ n a base) (one : b.members = [m])
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (sh : BoolShape b m n) (noIdx : m.numIndices = 0) (large : b.large = true)
    (noK : m.isK = false) (recursive : b.recursive = false)
    (recName : n.constant m.recursor.index = boolName.str "rec")
    (code : ReservedBoolean.RecursorSyntax b m n) : FamilyReads b m n s.env := by
  have rules := code.2
  rw [sh.ctors,List.map_cons,List.map_singleton] at rules
  have lowFields : sh.low.numFields = 0 := by
    have first := (List.cons.inj rules).1
    exact congrArg ConLeche.RecRule.nfields first
  have highFields : sh.high.numFields = 0 := by
    have second := List.singleton_inj.mp (List.cons.inj rules).2
    exact congrArg ConLeche.RecRule.nfields second
  have pf : b.recPrefix = 3 := by
    simp [Block.recPrefix,Block.constructors,one,sh.p,sh.ctors,List.zipIdx]
  have fc : m.former.translate n (familyFormals b.numUniverses) = boolFormerVal :=
    constantValEq sh.former (by rw [sh.u]; rfl) sh.formerType
  have lc : .ctorInfo (sh.low.translate n (familyFormals b.numUniverses)) b.numParams sh.low.numFields
      (n.constant m.former.index) = boolCtor false := by
    have cv : sh.low.translate n (familyFormals b.numUniverses) = (boolCtor false).toConstantVal :=
      constantValEq sh.ln (by rw [sh.u]; rfl) (sh.ctorType sh.lt)
    rw [cv,sh.p,lowFields,sh.former]; rfl
  have hc : .ctorInfo (sh.high.translate n (familyFormals b.numUniverses)) b.numParams sh.high.numFields
      (n.constant m.former.index) = boolCtor true := by
    have cv : sh.high.translate n (familyFormals b.numUniverses) = (boolCtor true).toConstantVal :=
      constantValEq sh.hn (by rw [sh.u]; rfl) (sh.ctorType sh.ht)
    rw [cv,sh.p,highFields,sh.former]; rfl
  have fi : replayFormer b m n = boolFormer := by
    unfold replayFormer replayShape singleBlock ConLeche.blockCapsAt ConLeche.BlockShape.memberNames
    rw [noIdx,sh.ctors,sh.p]
    simp only [List.map_cons,List.map_nil,List.getD_cons_zero]
    rw [fc]
    change ConLeche.ConstantInfo.indInfo boolFormerVal { all := [boolName], ctors := [n.constant sh.low.index,n.constant sh.high.index], neverZero := true } = _
    rw [sh.ln,sh.hn]; rfl
  have ri : indexedRecursorInfo b m n = boolRec := by
    have cv : m.recursor.translate n b.recFormals = boolMember.recursor.translate boolNames boolBlock.recFormals :=
      constantValEq recName (by rw [Block.recFormals,large,sh.u]; rfl) code.1
    rw [indexedRecursorInfo,cv,noIdx,pf,noK,code.2]; rfl
  refine ⟨?_,?_,?_⟩
  · rw [s.scope _ (fresh _ (formerEntry one)),sh.former,fi]; exact keep _ _ rfl
  · intro j
    have mem := List.mem_append_left b.recursors (List.mem_append_right b.formers
      (ctorEntryAt one (List.getElem?_eq_getElem j.isLt)))
    have vacant : Fresh Γ m.ctors[j].index := fresh _ mem
    rw [s.scope _ vacant]
    rcases j with ⟨(_ | _ | k),bound⟩
    · have jEq : m.ctors[0] = sh.low := by simp [sh.ctors]
      simp only [Fin.getElem_fin, jEq, sh.ln, lc]; exact keep _ _ rfl
    · have jEq : m.ctors[1] = sh.high := by simp [sh.ctors]
      simp only [Fin.getElem_fin, jEq, sh.hn, hc]; exact keep _ _ rfl
    · simp [sh.ctors] at bound; omega
  · rw [s.scope _ (fresh _ (recEntry one)),recName,ri]; exact keep _ _ rfl

theorem replayBoolAtExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m base}
    (keep : Keeps env base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (nonempty : m ∈ b.members) (bool : m.former.name = boolName)
    (noRec : b.recursive = false) (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (s.Extension (.family b :: prior) Δ) := by
  have shared (one : b.members = [m]) (recName : m.recursor.name = m.former.name.str "rec")
      (indices : (b.entries.map (·.constant.index)).Nodup)
      (code : (∀ e ∈ b.entries, (auxiliaryNames xs base).constant e.constant.index = e.constant.name) →
        ∀ sh : BoolShape b m (auxiliaryNames xs base), m.numIndices = 0 ∧ b.large = true ∧ m.isK = false ∧
        ReservedBoolean.RecursorSyntax b m (auxiliaryNames xs base) ∧ MajorReplay b m (auxiliaryNames xs base)) :
      Nonempty (s.Extension (.family b :: prior) Δ) := by
    obtain ⟨l,r,cs,_,_,ln,rn,_⟩ := ReservedBoolean.matchFields one bool matched
    have rn' : m.recursor.name = boolName.str "rec" := recName.trans (congrArg (·.str "rec") bool)
    have allowed (e : Entry) (he : e ∈ b.entries) : e.constant.name ∈ pinNames := by
      rw [entriesSingle one] at he
      simp only [memberEntries,cs,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp only [pinNames,Constructor.toConstant,bool,ln,rn,rn',List.mem_cons,true_or,or_true]
    have named := reservedFamilyNames hist suffix step matched base (fun e he => extendedBasisName keep (namesStored (allowed e he)))
    obtain ⟨sh⟩ := boolShape one bool names matched named
    obtain ⟨noIdx,large,noK,rec,majors⟩ := code named sh
    have nRec := (named _ (recEntry one)).trans rn'
    have reads := boolReads keep s one fresh sh noIdx large noK noRec nRec rec
    have pinned : PinnedNames (.family b :: prior) (auxiliaryNames xs base) := fun _ _ key keep =>
      historyNamesOnPrefix hist suffix _ key (List.mem_append_left _ keep)
    exact replayMatchedExtension s history fresh names matched step one indices allowed named
      (.inr (by simp [sh.ctors])) reads majors pinned
  cases step with
  | empty member family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ nonempty)
    subst member
    obtain ⟨_,_,cs,_⟩ := ReservedBoolean.matchFields family.single bool matched
    rw [family.noConstructors] at cs; contradiction
  | recursive _ family _ _ _ _ _ => exact Bool.noConfusion (noRec.symm.trans family.recursive)
  | «mutual» _ family _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | directRecursive member family _ _ _ _ => exact Bool.noConfusion (noRec.symm.trans family.recursive)
  | direct member family indices _ recName _ =>
    have same := List.mem_singleton.mp (family.single ▸ nonempty)
    subst member
    apply shared family.single recName indices
    intro named sh
    have flags : b.large = true ∧ m.isK = false := by
      obtain ⟨l,_,raw,elim,_⟩ := family.shape
      obtain rfl : l = .succ .zero := Expr.sort.inj (raw.symm.trans sh.raw)
      rcases elim with ⟨_,large,k⟩ | ⟨bad,_,_⟩
      · exact ⟨large,k⟩
      · cases bad
    refine ⟨family.noIndices,flags.1,flags.2,?_,?_⟩
    · exact ReservedBoolean.recursorSyntaxOfMatch family bool matched named
    · intro c us args major len bounded dom body h
      rw [family.noIndices,Nat.add_zero] at len
      exact family.comparands _ c major len bounded h
  | nonrecursive member family indices _ recName types bodies =>
    have same := List.mem_singleton.mp (family.single ▸ nonempty)
    subst member
    apply shared family.single recName indices
    intro _ sh
    obtain ⟨o⟩ := family.frame
    obtain ⟨i,l,k⟩ := indexedBoolFlags family o sh
    exact ⟨i,l,k,indexedBoolCode family sh s.interprets.1 (types _ (recEntry family.single)).1
      (fun c h => (bodies c h).1),o.comparands family.single _⟩

theorem replayBoolExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a env) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (nonempty : m ∈ b.members) (bool : m.former.name = boolName)
    (noRec : b.recursive = false) (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (s.Extension (.family b :: prior) Δ) :=
  replayBoolAtExtension (fun _ _ h => h) hist suffix s history fresh names step nonempty bool noRec matched

theorem replayBool {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a env) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (nonempty : m ∈ b.members) (bool : m.former.name = boolName)
    (noRec : b.recursive = false) (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (HistoryModel V (.family b :: prior) Δ (basisNames xs) a env) :=
  HistoryModel.Extension.nonemptyAfter (replayBoolExtension hist suffix s history fresh names step nonempty bool noRec matched)

end VLean.TermAdmission.SmallBasis
