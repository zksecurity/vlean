import Proof.TermAdmission.ReservedIndexed
import Proof.TermAdmission.BasisShapes

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open ConLeche.Model

private theorem entryAt {b : Block} {e : Entry} (mem : e ∈ b.entries) :
    (match e.position with
      | .former i => b.members[i]?.map (·.former)
      | .ctor i j => (do (← b.members[i]?).ctors[j]?.map (·.toConstant))
      | .recursor i => b.members[i]?.map (·.recursor)) = some e.constant := by
  rcases List.mem_append.mp mem with fm | rec
  · rcases List.mem_append.mp fm with fe | ct
    · obtain ⟨⟨m,i⟩,hm,rfl⟩ := List.mem_map.mp fe
      change b.members[i]?.map (·.former) = some m.former
      rw [List.mk_mem_zipIdx_iff_getElem?.mp hm]; rfl
    · obtain ⟨⟨m,i⟩,hm,ce⟩ := List.mem_flatMap.mp ct
      obtain ⟨⟨c,j⟩,hc,rfl⟩ := List.mem_map.mp ce
      simp [List.mk_mem_zipIdx_iff_getElem?.mp hm,List.mk_mem_zipIdx_iff_getElem?.mp hc]
  · obtain ⟨⟨m,i⟩,hm,rfl⟩ := List.mem_map.mp rec
    change b.members[i]?.map (·.recursor) = some m.recursor
    rw [List.mk_mem_zipIdx_iff_getElem?.mp hm]; rfl

def pinNames : List ConLeche.Name :=
  [ConLeche.eqName,ConLeche.eqReflName,ConLeche.eqName.str "rec",ConLeche.boolName,
    ConLeche.boolFalseName,ConLeche.boolTrueName,ConLeche.boolName.str "rec",
    ConLeche.natName,ConLeche.natZeroName,ConLeche.natSuccName,ConLeche.natName.str "rec",
    ConLeche.listName,ConLeche.listNilName,ConLeche.listConsName,ConLeche.listName.str "rec"]

theorem namesStored {k : ConLeche.Name} (member : k ∈ pinNames) : (env.find? k).isSome = true := by
  simp only [pinNames,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> decide

private def roleAfterLookup (h : Reserved.History) (b : Block) (e : Constant) : Option ReservedRole :=
  if !Reserved.blockMatches h b || !Reserved.protectedNames.contains e.name then none else
    let n := e.name
    let pins := [StringPin.stringType, .listNil, .listCons, .charType]
    some { natAddress := n == ConLeche.natName,
           natCtorAddress := if n == ConLeche.natZeroName then some false else
             if n == ConLeche.natSuccName then some true else none,
           natOpClass := if n == ConLeche.natSuccName then 15 else 0,
           boolCtorAddress := if n == ConLeche.boolTrueName then some true else
             if n == ConLeche.boolFalseName then some false else none,
           stringAddress := pins.find? fun p => n == stringName p }

private theorem tagged {k a b : ConLeche.Name} {av bv v : Bool}
    (hit : (if k == a then some av else if k == b then some bv else none) = some v) :
    (v = av ∧ k = a) ∨ (v = bv ∧ k = b) := by
  split at hit
  · rename_i eq
    exact .inl ⟨(Option.some.inj hit).symm, beq_iff_eq.mp eq⟩
  · split at hit
    · rename_i eq
      exact .inr ⟨(Option.some.inj hit).symm, beq_iff_eq.mp eq⟩
    · contradiction

theorem rolesSupportedByName {h : Reserved.History} {b : Block} {n : Names} {e : Entry}
    (mem : e ∈ b.entries) (matched : Reserved.blockMatches h b = true)
    (named : n.constant e.constant.index = e.constant.name) :
    StageRole n e (Reserved.roles h b e.position) := by
  have known := entryAt mem
  have hits : Reserved.roles h b e.position = roleAfterLookup h b e.constant := by
    cases pos : e.position with
    | former i =>
      cases hit : b.members[i]? with
      | none => simp [pos,hit] at known
      | some x =>
        have read : x.former = e.constant := by simpa [pos,hit] using known
        simp [Reserved.roles,hit,roleAfterLookup,read]
    | recursor i =>
      cases hit : b.members[i]? with
      | none => simp [pos,hit] at known
      | some x =>
        have read : x.recursor = e.constant := by simpa [pos,hit] using known
        simp [Reserved.roles,hit,roleAfterLookup,read]
    | ctor i j =>
      cases hit : b.members[i]? with
      | none => simp [pos,hit] at known
      | some x =>
        cases get : x.ctors[j]? with
        | none => simp [pos,hit,get] at known
        | some c =>
          have read : c.toConstant = e.constant := by simpa [pos,hit,get] using known
          simp [Reserved.roles,hit,get,roleAfterLookup,read]
  rw [hits]
  unfold roleAfterLookup
  rw [matched]
  simp only [Bool.not_true, Bool.false_or]
  split
  · intro r hr
    contradiction
  · intro r hr
    obtain rfl := Option.some.inj hr.symm
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro p hit
      let ps := [StringPin.stringType, .listNil, .listCons, .charType]
      change ps.find? (fun p => e.constant.name == stringName p) = some p at hit
      have yes : (e.constant.name == stringName p) = true :=
        List.find?_some (p := fun p => e.constant.name == stringName p) hit
      exact named.trans (beq_iff_eq.mp yes)
    · change (if e.constant.name == ConLeche.natSuccName then 15 else 0) = 0 ∨
        (if e.constant.name == ConLeche.natSuccName then 15 else 0) = 15
      split <;> simp
    · intro hit
      exact named.trans (beq_iff_eq.mp hit)
    · intro v hit
      have read := tagged (k := e.constant.name) (a := ConLeche.natZeroName)
        (b := ConLeche.natSuccName) (av := false) (bv := true) hit
      rcases read with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ <;> exact named.trans eq
    · intro v hit
      have read := tagged (k := e.constant.name) (a := ConLeche.boolTrueName)
        (b := ConLeche.boolFalseName) (av := true) (bv := false) hit
      rcases read with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ <;> exact named.trans eq

theorem rolesSupported {h : Reserved.History} {b : Block} {n : Names} {e : Entry}
    (mem : e ∈ b.entries) (matched : Reserved.blockMatches h b = true)
    (allowed : e.constant.name ∈ pinNames) (named : n.constant e.constant.index = e.constant.name) :
    StageRole n e (Reserved.roles h b e.position) :=
  rolesSupportedByName mem matched named

/-- Only the declared former, the constructor list and the counts enter
blockCapsAt. The normalized telescope and result are not consulted. -/
def replayShape (b : Block) (m : Member) (n : Names) : ConLeche.BlockShape :=
  singleBlock b m n (m.former.translate n (familyFormals b.numUniverses)).type .zero

def replayFormer (b : Block) (m : Member) (n : Names) : ConLeche.ConstantInfo :=
  .indInfo (m.former.translate n (familyFormals b.numUniverses))
    (ConLeche.blockCapsAt (replayShape b m n) 0 b.recursive)

theorem replayFormerEq {b : Block} {m : Member} {roles ann Γ} (o : IndexedFrame roles ann Γ b m) (n : Names) :
    replayFormer b m n = o.formerInfo n := rfl

structure FamilyReads (b : Block) (m : Member) (n : Names) (E : ConLeche.Env) : Prop where
  former : E.find? (n.constant m.former.index) = some (replayFormer b m n)
  ctors : ∀ j : Fin m.ctors.length, E.find? (n.constant m.ctors[j].index) = some (.ctorInfo
    (m.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams m.ctors[j].numFields
    (n.constant m.former.index))
  recursor : E.find? (n.constant m.recursor.index) = some (indexedRecursorInfo b m n)

theorem FamilyReads.stores {b : Block} {m : Member} {n : Names} {E : ConLeche.Env}
    (lookups : FamilyReads b m n E) (one : b.members = [m]) : StoresFamily n E b := by
  intro e he
  have arity : (familyFormals b.numUniverses).length = b.numUniverses := by simp [familyFormals]
  rcases singleEntries one he with rfl | ⟨j,rfl⟩ | rfl
  · refine ⟨_,lookups.former,familyFormalsDistinct _,arity,rfl,rfl,m,by simp [one],?_,?_,?_,?_,?_⟩
    · rw [blockCapsAt_all,one]; rfl
    · exact (blockCapsAt_tele ..).1
    · exact (blockCapsAt_tele ..).2
    · exact singleBlock_eta ..
    · rw [blockCapsAt_ctors]
      change (m.ctors.map _).map _ = _
      simp [List.map_map,Constant.translate,Function.comp_def]
  · exact ⟨_,lookups.ctors j,familyFormalsDistinct _,arity,rfl,rfl,m,m.ctors[j],by simp [one],
      List.getElem?_eq_getElem j.isLt,rfl,rfl,rfl⟩
  · refine ⟨_,lookups.recursor,b.recDistinct,b.recArity,rfl,rfl,m,by simp [one],rfl,rfl,rfl,?_⟩
    simp [indexedRecursorInfo,blockRule,List.map_map,Function.comp_def,Constant.translate,ConLeche.ConstantInfo.toConstantVal]

theorem replayMatchedExtension {V : Type _} [ConLeche.SetTheory V] {prior Γ Δ b n a m base}
    (s : HistoryModel V prior Γ n a base) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (names : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m])
    (indices : (b.entries.map (·.constant.index)).Nodup)
    (allowed : ∀ e ∈ b.entries, e.constant.name ∈ pinNames)
    (named : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name)
    (noStructure : 0 < m.numIndices ∨ m.ctors.length ≠ 1)
    (reads : FamilyReads b m n s.env)
    (majors : MajorReplay b m n)
    (pinned : PinnedNames (.family b :: prior) n) :
    Nonempty (s.Extension (.family b :: prior) Δ) := by
  let roles := Reserved.roles (canonical prior)
  let after := published roles Γ b
  have owners := (owned history).1
  have stores := reads.stores one
  have staged := stagedAgreementsWithPins (roles := roles) (es := b.entries) s.agreements owners
    (fun _ => id) fresh (fun e mem => rolesSupported mem matched (allowed e mem) (named e mem)) (fun e mem => by
      obtain ⟨ci,hit,nd,len,ty,_⟩ := stores e mem
      exact ⟨ci,hit,len,nd,ty⟩)
  have source : SingleSource Γ b m := ⟨one,fresh,owners⟩
  obtain ⟨proj,bodiesAgree,eta⟩ := source.replayProjections noStructure staged
  obtain ⟨rec,domain,K⟩ := source.replayRecursors reads.former reads.ctors reads.recursor
    s.interprets.2.1 (singleIndices one indices) majors staged
  have envAg : EnvironmentAgreement after.1 n s.env :=
    ⟨staged.environment.primitiveLookup,staged.environment.boolCtorLookup,staged.environment.natCtorLookup,
     staged.environment.stringLookup,staged.environment.stringHead,staged.environment.natLookup,
     staged.environment.typeLookup,staged.environment.definitionLookup⟩
  have ag : CoreSoundness.Agreements after.1 after.2 n s.env :=
    ⟨envAg,proj,bodiesAgree,eta,rec,domain,K,⟨staged.quotientLift.liftLookup,staged.quotientLift.mkLookup⟩,
     ⟨staged.quotientInd.indLookup⟩⟩
  rw [familyResult step]
  -- The installed records were read in s.env itself. These blocks have no
  -- projection provider, so replay uses exactly the previous table lookups.
  exact s.reuseFamilyExtension history fresh names (fun _ _ _ => matched) ((familyResult step) ▸ step)
    ⟨s.env,ag,stores,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩ pinned

theorem replayMatched {V : Type _} [ConLeche.SetTheory V] {prior Γ Δ b n a m base}
    (s : HistoryModel V prior Γ n a base) (history : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (names : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m])
    (indices : (b.entries.map (·.constant.index)).Nodup)
    (allowed : ∀ e ∈ b.entries, e.constant.name ∈ pinNames)
    (named : ∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name)
    (noStructure : 0 < m.numIndices ∨ m.ctors.length ≠ 1)
    (reads : FamilyReads b m n s.env)
    (majors : MajorReplay b m n)
    (pinned : PinnedNames (.family b :: prior) n) :
    Nonempty (HistoryModel V (.family b :: prior) Δ n a base) :=
  HistoryModel.Extension.nonemptyAfter (replayMatchedExtension s history fresh names matched step one indices allowed named noStructure reads majors pinned)

end VLean.TermAdmission.SmallBasis
