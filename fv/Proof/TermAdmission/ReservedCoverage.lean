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

/-- Every recognized family identity uses at least one protected spelling. -/
theorem matchedProtected {b : Block} {h : Reserved.History} (matchOk : Reserved.blockMatches h b = true) :
    ∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames := by
  cases members : b.members with
  | nil => simp [Reserved.blockMatches,members] at matchOk
  | cons m ms =>
    cases ms with
    | cons => simp [Reserved.blockMatches,members] at matchOk
    | nil =>
      cases info : Reserved.familyRecord m.former.name with
      | none => simp [Reserved.blockMatches,members,info] at matchOk
      | some id =>
        simp [Reserved.blockMatches,members,info,Reserved.matchesType] at matchOk
        rcases familyRecordProtected info with pin | ⟨ct,rest,ctors,hp⟩
        · exact ⟨_,formerEntry members,matchOk.1.1.2.1.1.symm ▸ pin⟩
        · cases cs : m.ctors with
          | nil => simp [ctors,cs] at matchOk
          | cons ctor tail =>
            have h := matchOk.2 ctor ct.1 ct.2 (by rw [ctors,cs]; cases ct; exact .head _)
            have e := List.mem_append_left b.recursors (List.mem_append_right b.formers
              (ctorEntryAt members (j := 0) (by rw [cs]; rfl : m.ctors[0]? = some ctor)))
            exact ⟨_,e,h.1.1.symm ▸ hp⟩

theorem plainStep {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ Δ b a}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a env) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) :
    Nonempty (HistoryModel V (.family b :: prior) Δ (basisNames xs) a env) := by
  have noMatch : Reserved.blockMatches (canonical prior) b = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨e,he,hp⟩ := matchedProtected hit
    exact ordinary e he hp
  have noName (e : Entry) (he : e ∈ b.entries) : canonical (.family b :: prior) e.constant.index = none := by
    have mem : (e.constant.index,e.constant.name) ∈ (Declaration.family b).constants := List.mem_map_of_mem he
    cases hit : (Declaration.family b).constants.lookup e.constant.index with
    | none =>
      have bad := List.lookup_eq_none_iff.mp hit _ mem
      simp at bad
    | some name => simp [canonical,hit,noMatch]
  have fallback (e : Entry) (he : e ∈ b.entries) : ∃ j,
      (basisNames xs).constant e.constant.index = .num .anonymous j ∧
      env.find? ((basisNames xs).constant e.constant.index) = none := by
    have live : (e.constant.index,e.constant.name) ∈ historyEntries (.family b :: prior) :=
      List.mem_append_left _ (List.mem_map_of_mem he)
    rcases historyNameCases hist suffix live env with ⟨k,hit,_,_⟩ | off
    · rw [noName e he] at hit; contradiction
    · exact off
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
