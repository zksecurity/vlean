import Proof.TermAdmission.ReservedColumns

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (eqName eqReflName)

/-- The basis uses public pin names, independently of the source's allocation. -/
abbrev auxiliaryNames (xs : List Declaration) (base : ConLeche.Env) :=
  historyNames xs (base.consts.map (·.name))

abbrev basisNames (xs : List Declaration) := auxiliaryNames xs env

theorem extendedBasisName {base : ConLeche.Env} (keep : Keeps env base) {k : ConLeche.Name}
    (stored : (env.find? k).isSome = true) : (base.find? k).isSome = true := by
  obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp stored
  rw [keep k ci found]; rfl

theorem replayEqAtExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m base}
    (keep : Keeps env base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (noRec : b.recursive = false) (nonempty : m ∈ b.members) (eq : m.former.name = eqName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (s.Extension (.family b :: prior) Δ) := by
  cases step with
  | empty member family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ nonempty)
    subst member
    obtain ⟨_,_,_,p,_⟩ := ReservedEquality.eqMatchShape family.single eq matched
    have no := family.noParams
    omega
  | direct member family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ nonempty)
    subst member
    obtain ⟨_,_,_,p,_⟩ := ReservedEquality.eqMatchShape family.single eq matched
    have no := family.noParams
    omega
  | directRecursive member family _ _ _ _ =>
    have same := List.mem_singleton.mp (family.single ▸ nonempty)
    subst member
    obtain ⟨_,_,_,p,_⟩ := ReservedEquality.eqMatchShape family.single eq matched
    have no := family.noParams
    omega
  | recursive _ family _ _ _ _ _ => exact Bool.noConfusion (noRec.symm.trans family.recursive)
  | «mutual» _ family _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | nonrecursive member family indices unique recName types bodies =>
    have same := List.mem_singleton.mp (family.single ▸ nonempty)
    subst member
    let n := auxiliaryNames xs base
    obtain ⟨c,ctors,_,_,cn,_,_⟩ := ReservedEquality.eqMatchShape family.single eq matched
    have rn : m.recursor.name = eqName.str "rec" := recName.trans (congrArg (·.str "rec") eq)
    have allowed (e : Entry) (he : e ∈ b.entries) : e.constant.name ∈ pinNames := by
      rw [entriesSingle family.single] at he
      simp only [memberEntries,ctors,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl | rfl | rfl <;> simp only [pinNames,Constructor.toConstant,eq,cn,rn,List.mem_cons,true_or,or_true]
    have named := reservedFamilyNames hist suffix (.nonrecursive _ family indices unique recName types bodies)
      matched base (fun e he => extendedBasisName keep (namesStored (allowed e he)))
    obtain ⟨c',aligned⟩ := ReservedEquality.alignFromMatch family.single eq matched s.interprets.1 named types
    have code := ReservedEquality.recursorSyntax (.nonrecursive _ family indices unique recName types bodies)
      noRec aligned (fun _ _ h => ReservedEquality.annotationsAligned s.interprets.1 h)
    obtain ⟨o⟩ := family.frame
    have recMem := recEntry family.single
    have formerMem := formerEntry family.single
    obtain ⟨_,idx,_,fRecord,cRecord,rRecord⟩ := eqRecords family ((named _ recMem).trans rn) aligned code o
    have hitF : s.env.find? (n.constant m.former.index) = some (o.formerInfo n) := by
      rw [s.scope _ (fresh _ formerMem),aligned.formerName,fRecord]
      exact keep _ _ rfl
    have hitC (j : Fin m.ctors.length) : s.env.find? (n.constant m.ctors[j].index) = some (.ctorInfo
        (m.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams m.ctors[j].numFields
        (n.constant m.former.index)) := by
      have jc : m.ctors[j] = c' := List.mem_singleton.mp (aligned.ctors ▸ List.getElem_mem ..)
      have mem := List.mem_append_left b.recursors (List.mem_append_right b.formers
        (ctorEntryAt family.single (List.getElem?_eq_getElem j.isLt)))
      have vacant : Fresh Γ m.ctors[j].index := fresh _ mem
      rw [s.scope _ vacant,jc,aligned.ctorName,cRecord]
      exact keep _ _ rfl
    have hitR : s.env.find? (n.constant m.recursor.index) = some (indexedRecursorInfo b m n) := by
      rw [s.scope _ (fresh _ recMem),named _ recMem,rn,rRecord]
      exact keep _ _ rfl
    have pinned : PinnedNames (.family b :: prior) n := fun _ _ key keep =>
      historyNamesOnPrefix hist suffix _ key (List.mem_append_left _ keep)
    exact replayMatchedExtension s history fresh names matched (.nonrecursive _ family indices unique recName types bodies)
      family.single indices allowed named (.inl (by omega)) ⟨(replayFormerEq o _).symm ▸ hitF,hitC,hitR⟩
      (o.comparands family.single n) pinned

theorem replayEqExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a env) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (noRec : b.recursive = false) (nonempty : m ∈ b.members) (eq : m.former.name = eqName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (s.Extension (.family b :: prior) Δ) :=
  replayEqAtExtension (fun _ _ h => h) hist suffix s history fresh names step noRec nonempty eq matched

theorem replayEq {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a m}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a env) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index) (names : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (noRec : b.recursive = false) (nonempty : m ∈ b.members) (eq : m.former.name = eqName)
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    Nonempty (HistoryModel V (.family b :: prior) Δ (basisNames xs) a env) :=
  HistoryModel.Extension.nonemptyAfter (replayEqExtension hist suffix s history fresh names step noRec nonempty eq matched)

end VLean.TermAdmission.SmallBasis
