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

private theorem notInductiveRecord (n : ConLeche.Name) (cs : List ConLeche.ConstantInfo) (np : Nat) :
    Reserved.record n ≠ some (.indDecl cs np) := by
  intro hit
  dsimp only [Reserved.record] at hit
  split at hit
  · exact ConLeche.Declaration.noConfusion (Option.some.inj hit)
  · split at hit
    · exact ConLeche.Declaration.noConfusion (Option.some.inj hit)
    · split at hit
      · exact ConLeche.Declaration.noConfusion (Option.some.inj hit)
      · cases hit

private theorem noBlockRecord (h : Reserved.History) (b : Block) :
    Reserved.blockMatches h b = false := by
  cases hd : b.members.head? with
  | none => simp [Reserved.blockMatches,hd]
  | some member =>
    cases hit : Reserved.record member.former.name with
    | none => simp [Reserved.blockMatches,hd,hit]
    | some record =>
      cases record <;> try (solve | simp [Reserved.blockMatches,hd,hit])
      exact (notInductiveRecord _ _ _ hit).elim

private theorem noFamilyName (prior : List Declaration) {b : Block} {e : Entry}
    (member : e ∈ b.entries) : canonical (.family b :: prior) e.constant.index = none := by
  have found : (Declaration.family b).constants.lookup e.constant.index ≠ none := by
    intro missing
    have mem : (e.constant.index,e.constant.name) ∈ (Declaration.family b).constants :=
      List.mem_map_of_mem member
    have ne := List.lookup_eq_none_iff.mp missing _ mem
    simp at ne
  simp only [canonical,noBlockRecord,Bool.false_eq_true,ite_false]
  split
  · rfl
  · contradiction

/-- With the current reserved records, a family receives ordinary fresh names.
The installer can be plugged into the sequential fold without adapting its
valuation or the statements of the point and quotient cases. -/
theorem familyExtensionsOfPlain {V : Type _} [ConLeche.SetTheory V]
    {xs : List Declaration} {final : Context} (history : Admits xs final)
    (install : PlainFamilyInstallation V) (a : Nat → List Nat → V) :
    FamilyExtensions V xs a .empty := by
  intro prior before after b suffix earlier fresh _ _ step s
  have vacant (e : Entry) (mem : e ∈ b.entries) :=
    s.scope e.constant.index (fresh e mem)
  have noRoles (e : Entry) (_ : e ∈ b.entries) :
      Reserved.roles (canonical prior) b e.position = none := by
    simp only [Reserved.roles,noBlockRecord,Bool.not_false,Bool.true_or,ite_true]
    cases e.position <;> simp
  have ordinary (e : Entry) (mem : e ∈ b.entries) :
      let n := (historyNames xs (ConLeche.Env.empty.consts.map (·.name))).constant e.constant.index
      ConLeche.reservedBasisNames.contains n = false ∧
        ConLeche.litGuardNames.contains n = false ∧ ConLeche.natOpName n = false := by
    have present : (e.constant.index,e.constant.name) ∈ historyEntries (.family b :: prior) :=
      List.mem_append_left _ (List.mem_map_of_mem mem)
    rcases historyNameCases history suffix present .empty with ⟨_,hit,_⟩ | ⟨j,num,_⟩
    · rw [noFamilyName prior mem] at hit
      contradiction
    · dsimp only
      rw [num]
      exact ⟨(PointInstallName.numeric j).basis,(PointInstallName.numeric j).literal,rfl⟩
  have pinned : PinnedNames (.family b :: prior) (historyNames xs []) := fun _ _ hit keep =>
    historyNamesOnPrefix history suffix [] hit (List.mem_append_left _ keep)
  obtain ⟨E,m,keep,agree,cover,ag,stored,unpublished,pins⟩ :=
    install s earlier step vacant noRoles ordinary pinned
  exact s.family m keep agree cover ag stored unpublished pins

end VLean.TermAdmission
