import Proof.TermAdmission.BooleanReplay
import Proof.TermAdmission.NaturalReplay
import Proof.TermAdmission.ListReplay
import Proof.TermAdmission.SequentialFamily
import Proof.Families.IndexedHistory

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open ConLeche (eqName boolName natName listName stringName charName)
open ConLeche.Model

theorem matchedBasisPointProtected {h : Reserved.History} {p : Point}
    (ok : Reserved.pointMatches h p = true)
    (retained : p.name ∈ Reserved.protectedNames ++ env.consts.map (·.name)) :
    p.name ∈ Reserved.protectedNames := by
  apply Classical.byContradiction
  intro off
  have basis := (List.mem_append.mp retained).resolve_left off
  have ne (k : ConLeche.Name) (pin : k ∈ Reserved.protectedNames) : p.name ≠ k := fun eq => off (eq.symm ▸ pin)
  have noWrapper : Reserved.record p.name = none := by
    simp only [Reserved.record,ne (.str .anonymous "optParam") (by decide),ne (.str .anonymous "outParam") (by decide),
      ne (.str .anonymous "semiOutParam") (by decide),ne ConLeche.eagerReduceName (by decide),
      ne ConLeche.quotSoundName (by decide),or_self,ite_false]
  have keys : (env.consts.map (·.name)).all (fun n => (Reserved.NatData.points.lookup n).isNone) = true := by decide
  have absent := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp keys p.name basis)
  cases value : p.value <;> simp [Reserved.pointMatches,noWrapper,Reserved.arithmeticPointMatches,absent,value] at ok

def familyKeys (key : ConLeche.Name) (id : Reserved.FamilyIdentity) : List ConLeche.Name :=
  id.former.1 :: (id.constructors.map Prod.fst ++ [key.str "rec"])

private theorem newFamiliesDisjoint (key : ConLeche.Name) (id : Reserved.FamilyIdentity)
    (hand : Reserved.familyRecord key = none) (generated : Reserved.NatData.families.lookup key = some id) :
    ∀ n ∈ familyKeys key id, n ∉ pinNames := by
  have table : Reserved.NatData.families.all (fun e =>
      (Reserved.familyRecord e.1).isSome || (familyKeys e.1 e.2).all (fun n => !pinNames.contains n)) = true := by decide
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp generated
  have mem : (key,id) ∈ Reserved.NatData.families := eq ▸ List.mem_append_right l (.head r)
  have disjoint := List.all_eq_true.mp table (key,id) mem
  simp only [hand,Option.isSome_none,Bool.false_or] at disjoint
  intro n hn hp
  have := List.all_eq_true.mp disjoint n hn
  rw [List.contains_iff_mem.mpr hp] at this
  contradiction

private theorem stepRecursorName {b : Block} {m : Member} {roles annotations Γ Δ}
    (step : FamilyStep roles annotations Γ b Δ) (mem : m ∈ b.members) :
    m.recursor.name = m.former.name.str "rec" := by
  cases step with
  | «mutual» _ _ _ _ keys _ _ => exact keys m mem
  | nonrecursive _ h _ _ key _ _ | recursive _ h _ _ key _ _ =>
    obtain rfl := List.mem_singleton.mp (h.single ▸ mem)
    exact key
  | empty _ h _ _ key _ | direct _ h _ _ key _ | directRecursive _ h _ _ key _ =>
    obtain rfl := List.mem_singleton.mp (h.single ▸ mem)
    exact key

private theorem familyRecordProtected {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord name = some id) :
    id.former.1 ∈ Reserved.protectedNames ∨ ∃ ct rest, id.constructors = ct :: rest ∧ ct.1 ∈ Reserved.protectedNames := by
  unfold Reserved.familyRecord at found
  dsimp only at found
  split at found
  · rename_i h; obtain rfl := Option.some.inj found.symm; exact .inl (h.symm ▸ (by decide : eqName ∈ Reserved.protectedNames))
  · split at found
    · rename_i _ h; obtain rfl := Option.some.inj found.symm; exact .inl (h.symm ▸ (by decide : natName ∈ Reserved.protectedNames))
    · split at found
      · obtain rfl := Option.some.inj found.symm; exact .inr ⟨_,_,rfl,by change ConLeche.boolFalseName ∈ Reserved.protectedNames; decide⟩
      · split at found
        · obtain rfl := Option.some.inj found.symm; exact .inr ⟨_,_,rfl,by change ConLeche.listNilName ∈ Reserved.protectedNames; decide⟩
        · split at found
          · rename_i _ _ _ _ h; obtain rfl := Option.some.inj found.symm; exact .inl (h.symm ▸ (by decide : charName ∈ Reserved.protectedNames))
          · split at found
            · rename_i _ _ _ _ _ h; obtain rfl := Option.some.inj found.symm; exact .inl (h.symm ▸ (by decide : ConLeche.stringName ∈ Reserved.protectedNames))
            · contradiction

/-- A recognized family either has a protected entry or does not collide with
any auxiliary key in the small basis. -/
theorem matchedFamilyKeysWith {b : Block} {h : Reserved.History} {roles annotations Γ Δ}
    (occupied : List ConLeche.Name)
    (generatedKeys : ∀ m, b.members = [m] → ∀ id, Reserved.familyRecord m.former.name = none →
      Reserved.NatData.families.lookup m.former.name = some id → ∀ n ∈ familyKeys m.former.name id, n ∉ occupied)
    (step : FamilyStep roles annotations Γ b Δ) (matchOk : Reserved.blockMatches h b = true) :
    (∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames) ∨
      ∀ e ∈ b.entries, e.constant.name ∉ occupied := by
  cases members : b.members with
  | nil => simp [Reserved.blockMatches,members] at matchOk
  | cons m ms =>
    cases ms with
    | cons => simp [Reserved.blockMatches,members] at matchOk
    | nil =>
      cases info : Reserved.familyRecord m.former.name with
      | none =>
        cases generated : Reserved.NatData.families.lookup m.former.name with
        | none => simp [Reserved.blockMatches,members,info,generated] at matchOk
        | some id =>
          simp [Reserved.blockMatches,members,info,generated,Reserved.matchesType] at matchOk
          have disjoint := generatedKeys m members id info generated
          right
          intro e he
          rcases singleEntries members he with rfl | ⟨j,rfl⟩ | rfl
          · apply disjoint _
            exact List.mem_cons.mpr (.inl matchOk.1.1.2.1.1)
          · let j' : Fin id.constructors.length := ⟨j,Nat.lt_of_lt_of_eq j.isLt matchOk.1.2.symm⟩
            have pair : (m.ctors[j],id.constructors[j']) ∈ m.ctors.zip id.constructors :=
              List.mem_iff_getElem?.mpr ⟨j,List.getElem?_zip_eq_some.mpr
                ⟨List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem j'.isLt⟩⟩
            have name := (matchOk.2 _ _ _ pair).1.1
            apply disjoint _
            exact List.mem_cons.mpr (.inr (List.mem_append_left _
              (name.symm ▸ List.mem_map_of_mem (f := Prod.fst) (List.getElem_mem j'.isLt))))
          · apply disjoint _
            rw [stepRecursorName step (members ▸ .head _)]
            exact List.mem_cons.mpr (.inr (List.mem_append_right _ (.head _)))
      | some id =>
        simp [Reserved.blockMatches,members,info,Reserved.matchesType] at matchOk
        left
        rcases familyRecordProtected info with pin | ⟨ct,rest,ctors,hp⟩
        · exact ⟨_,formerEntry members,matchOk.1.1.2.1.1.symm ▸ pin⟩
        · cases cs : m.ctors with
          | nil => simp [ctors,cs] at matchOk
          | cons ctor tail =>
            have h := matchOk.2 ctor ct.1 ct.2 (by rw [ctors,cs]; cases ct; exact .head _)
            have e := List.mem_append_left b.recursors (List.mem_append_right b.formers
              (ctorEntryAt members (j := 0) (by rw [cs]; rfl : m.ctors[0]? = some ctor)))
            exact ⟨_,e,h.1.1.symm ▸ hp⟩

theorem matchedFamilyKeys {b : Block} {h : Reserved.History} {roles annotations Γ Δ}
    (step : FamilyStep roles annotations Γ b Δ) (matchOk : Reserved.blockMatches h b = true) :
    (∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames) ∨
      ∀ e ∈ b.entries, e.constant.name ∉ pinNames :=
  matchedFamilyKeysWith pinNames (fun m _ id => newFamiliesDisjoint m.former.name id) step matchOk

theorem plainNameCases {xs prior final Γ Δ b}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (e : Entry) (he : e ∈ b.entries) : ∃ j,
      (basisNames xs).constant e.constant.index = .num .anonymous j ∧
      env.find? ((basisNames xs).constant e.constant.index) = none := by
  have mem : (e.constant.index,e.constant.name) ∈ (Declaration.family b).constants := List.mem_map_of_mem he
  have live : (e.constant.index,e.constant.name) ∈ historyEntries (.family b :: prior) :=
    List.mem_append_left _ mem
  rcases historyNameCases hist suffix live env with ⟨key,hit,keep,_⟩ | off
  · have nd : ((Declaration.family b).constants.map Prod.fst).Nodup := by
      simp only [Declaration.constants,List.map_map,Function.comp_def]
      cases step <;> assumption
    cases matched : Reserved.blockMatches (canonical prior) b with
    | false => simp only [canonical,lookupOfMem nd mem,matched,ite_false,reduceCtorEq] at hit
    | true =>
      simp only [canonical,lookupOfMem nd mem,matched,ite_true,Option.some.injEq] at hit
      rw [← hit] at keep
      rcases List.mem_append.mp keep with prot | auxiliary
      · exact (ordinary e he prot).elim
      · rcases matchedFamilyKeys step matched with ⟨e',he',p'⟩ | disjoint
        · exact (ordinary e' he' p').elim
        · have keys : (env.consts.map (·.name)).all pinNames.contains = true := by decide
          exact (disjoint e he (List.contains_iff_mem.mp (List.all_eq_true.mp keys _ auxiliary))).elim
  · exact off

theorem plainStep {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a env) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) :
    Nonempty (HistoryModel V (.family b :: prior) Δ (basisNames xs) a env) := by
  let fallback := plainNameCases hist suffix step ordinary
  have vacant (e : Entry) (he : e ∈ b.entries) : s.env.find? ((basisNames xs).constant e.constant.index) = none :=
    (s.scope _ (fresh e he)).trans (fallback e he).choose_spec.2
  have ordinaryName (e : Entry) (he : e ∈ b.entries) :
      let name := (basisNames xs).constant e.constant.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false := by
    obtain ⟨j,num,_⟩ := fallback e he
    dsimp only
    rw [num]
    exact ⟨(PointInstallName.numeric j).basis,(PointInstallName.numeric j).literal,rfl⟩
  have pins : PinnedNames (.family b :: prior) (basisNames xs) := fun _ _ hit keep =>
    historyNamesOnPrefix hist suffix _ hit (List.mem_append_left _ keep)
  obtain ⟨E,m,keep,agree,cover,ag,stored,unpublished,pins'⟩ :=
    extendNonrecursiveFamily s earlier step vacant (fun _ _ => noReservedRoles ordinary _) ordinaryName pins
  exact s.family m keep agree cover ag stored unpublished pins'

/-- The basis needs special handling only when protected family names are present. -/
theorem familyExtensions {V : Type _} [ConLeche.SetTheory V] {xs final}
    (hist : Admits xs final)
    (allows : ∀ b, Declaration.family b ∈ xs → Covered (.family b))
    (a : Nat → List Nat → V) : FamilyExtensions V xs a env := by
  intro prior Γ Δ b suffix earlier fresh names auth step s
  have mem : Declaration.family b ∈ xs := by
    obtain ⟨ys,hy⟩ := suffix
    exact hy ▸ List.mem_append_right _ (.head _)
  by_cases plain : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames
  · exact plainStep hist suffix s earlier fresh step plain
  · have hp : ∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames := by
      exact Classical.byContradiction (fun off => plain (fun e he pin => off ⟨e,he,pin⟩))
    obtain ⟨e,he,pin⟩ := hp
    have matched := auth e he pin
    rcases allows b mem with ordinary | ⟨noRec,m,hm,eq | bool⟩ | ⟨isRec,m,hm,nat | list⟩
    · exact (plain ordinary).elim
    · exact replayEq hist suffix s earlier fresh names step noRec hm eq matched
    · exact replayBool hist suffix s earlier fresh names step hm bool noRec matched
    · exact replayNat hist suffix s earlier fresh names step isRec hm nat matched
    · exact (replayListExtension hist suffix s earlier fresh names step isRec hm list matched).elim
        (fun ex => ⟨ex.after⟩)

end VLean.TermAdmission.SmallBasis
