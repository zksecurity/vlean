import Proof.TermAdmission.SequentialHistory

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness
open ConLeche.Model ConLeche.Sem

/-- The plain-family installer provides this model extension at fresh,
ordinary names. Its output preserves the current interpretation. -/
abbrev PlainFamilyInstallation (V : Type _) [ConLeche.SetTheory V] : Prop :=
  ∀ {xs Γ after b n a roles annotations}
    (before : HistoryModel V xs Γ n a .empty), Admits xs Γ →
    FamilyStep roles annotations Γ b after →
    (∀ e ∈ b.entries, before.env.find? (n.constant e.constant.index) = none) →
    (∀ e ∈ b.entries, roles b e.position = none) →
    (∀ e ∈ b.entries, let name := n.constant e.constant.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false) →
    PinnedNames (.family b :: xs) n →
    ∃ (E : ConLeche.Env) (m : EnvModel V E),
      (∀ k ci, before.env.find? k = some ci → E.find? k = some ci) ∧
      AgreeOn before.env before.model.M m.M ∧ LfpCover m [] ∧
      CoreSoundness.Agreements after.1 after.2 n E ∧ StoresFamily n E b ∧
      (∀ i, Fresh after i → Fresh Γ i ∧ E.find? (n.constant i) = before.env.find? (n.constant i)) ∧
      PinnedNames (.family b :: xs) n

theorem noReservedRoles {b : Block} {h : Reserved.History}
    (unprotected : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (pos : Position) : Reserved.roles h b pos = none := by
  cases pos with
  | former i =>
    cases get : b.members[i]? with
    | none => simp [Reserved.roles,get]
    | some m =>
      have mem : (⟨m.former,.former i,b.numUniverses⟩ : Entry) ∈ b.entries :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr get,rfl⟩))
      simp [Reserved.roles,get]
      exact fun _ => unprotected _ mem
  | recursor i =>
    cases get : b.members[i]? with
    | none => simp [Reserved.roles,get]
    | some m =>
      have mem : (⟨m.recursor,.recursor i,b.numUniverses+b.large.toNat⟩ : Entry) ∈ b.entries :=
        List.mem_append_right _ (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr get,rfl⟩)
      simp [Reserved.roles,get]
      exact fun _ => unprotected _ mem
  | ctor i j =>
    cases get : b.members[i]? with
    | none => simp [Reserved.roles,get]
    | some m =>
      cases atCtor : m.ctors[j]? with
      | none => simp [Reserved.roles,get,atCtor]
      | some c =>
        have mem : (⟨c.toConstant,.ctor i j,b.numUniverses⟩ : Entry) ∈ b.entries :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr get,
              List.mem_map.mpr ⟨(c,j),List.mk_mem_zipIdx_iff_getElem?.mpr atCtor,rfl⟩⟩))
        simp [Reserved.roles,get,atCtor]
        exact fun _ => unprotected _ mem

private theorem familyCanonicalProtected {prior : List Declaration} {b : Block} {e : Entry}
    (member : e ∈ b.entries) {k : ConLeche.Name}
    (hit : canonical (.family b :: prior) e.constant.index = some k)
    (protect : k ∈ Reserved.protectedNames) :
    ∃ c ∈ b.entries, c.constant.name ∈ Reserved.protectedNames := by
  cases found : (Declaration.family b).constants.lookup e.constant.index with
  | none =>
    have mem : (e.constant.index,e.constant.name) ∈ (Declaration.family b).constants :=
      List.mem_map_of_mem member
    have ne := List.lookup_eq_none_iff.mp found _ mem
    simp at ne
  | some name =>
    have accepted : (if Reserved.blockMatches (canonical prior) b then some name else none) = some k := by
      simpa only [canonical,found] using hit
    have eq : name = k := Option.some.inj (Option.ite_none_right_eq_some.mp accepted).2
    obtain ⟨l,r,split,_⟩ := List.lookup_eq_some_iff.mp found
    have mem : (e.constant.index,name) ∈ (Declaration.family b).constants :=
      split ▸ List.mem_append_right l (List.Mem.head r)
    obtain ⟨c,hc,hn⟩ := List.mem_map.mp mem
    have nameEq : c.constant.name = k := (congrArg Prod.snd hn).trans eq
    exact ⟨c,hc,nameEq.symm ▸ protect⟩

/-- A block without protected entries gets numerical names in the empty
auxiliary model. The same choice of names works at every earlier prefix. -/
theorem familyExtensionsOfPlain {V : Type _} [ConLeche.SetTheory V]
    {xs : List Declaration} {final : Context} (history : Admits xs final)
    (unprotected : ∀ b, Declaration.family b ∈ xs → ∀ e ∈ b.entries,
      e.constant.name ∉ Reserved.protectedNames)
    (install : PlainFamilyInstallation V) (a : Nat → List Nat → V) :
    FamilyExtensions V xs a .empty := by
  intro prior before after b suffix earlier fresh _ _ step s
  have vacant (e : Entry) (mem : e ∈ b.entries) :=
    s.scope e.constant.index (fresh e mem)
  have familyMem : Declaration.family b ∈ xs := by
    obtain ⟨later,eq⟩ := suffix
    exact eq ▸ List.mem_append_right _ (.head _)
  have noRoles (e : Entry) (_ : e ∈ b.entries) :
      Reserved.roles (canonical prior) b e.position = none := noReservedRoles (unprotected b familyMem) _
  have ordinary (e : Entry) (mem : e ∈ b.entries) :
      let n := (historyNames xs (ConLeche.Env.empty.consts.map (·.name))).constant e.constant.index
      ConLeche.reservedBasisNames.contains n = false ∧
        ConLeche.litGuardNames.contains n = false ∧ ConLeche.natOpName n = false := by
    have present : (e.constant.index,e.constant.name) ∈ historyEntries (.family b :: prior) :=
      List.mem_append_left _ (List.mem_map_of_mem mem)
    rcases historyNameCases history suffix present .empty with ⟨_,hit,_⟩ | ⟨j,num,_⟩
    · rename_i k kept
      have protect : k ∈ Reserved.protectedNames := by simpa [ConLeche.Env.empty] using kept.1
      obtain ⟨c,hc,pin⟩ := familyCanonicalProtected mem hit protect
      exact (unprotected b familyMem c hc pin).elim
    · dsimp only
      rw [num]
      exact ⟨(PointInstallName.numeric j).basis,(PointInstallName.numeric j).literal,rfl⟩
  have pinned : PinnedNames (.family b :: prior) (historyNames xs []) := fun _ _ hit keep =>
    historyNamesOnPrefix history suffix [] hit (List.mem_append_left _ keep)
  obtain ⟨E,m,keep,agree,cover,ag,stored,unpublished,pins⟩ :=
    install s earlier step vacant noRoles ordinary pinned
  exact s.family m keep agree cover ag stored unpublished pins

end VLean.TermAdmission
