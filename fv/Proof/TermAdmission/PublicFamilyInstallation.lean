import Proof.TermAdmission.PublicHistoryFold
import Proof.TermAdmission.BasisPublicReads
import Proof.Families.FamilyIotaWiring

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.SetTheory ConLeche.Model ConLeche.Sem

/-- The extra recursor readings returned by a freshly installed family. -/
def PublicFamilyStage {V : Type _} [SetTheory V] {prior before n a base}
    (s : HistoryModel V prior before n a base) (b : Block) (after : Context) : Prop :=
  ∃ (E : Env) (m : EnvModel V E),
    Keeps s.env E ∧ AgreeOn s.env s.model.M m.M ∧ LfpCover m [] ∧
    Agreements after.1 after.2 n E ∧ StoresFamily n E b ∧
    (∀ i, Fresh after i → Fresh before i ∧ E.find? (n.constant i) = s.env.find? (n.constant i)) ∧
    PinnedNames (.family b :: prior) n ∧ FamilyIotaReads m n b ∧ KeepsTables s.env E

theorem finishStage {V : Type _} [SetTheory V] {prior before n a b after base}
    (s : HistoryModel V prior before n a base) (stage : PublicFamilyStage s b after) :
    ∃ ex : s.Extension (.family b :: prior) after, FamilyIotaReads ex.after.model.normalize n b := by
  obtain ⟨E,m,keep,agree,cover,ag,stored,unpublished,pins,reads,tables⟩ := stage
  obtain ⟨ex,envEq,modelEq⟩ := s.familyExtension m keep tables agree cover ag stored unpublished pins
  have data := reads.extend stored (F := E) (m' := m.normalize) (fun _ _ h => h) m.normalize_agree
  have value : ex.after.model.normalize.M = m.normalize.M := by
    cases envEq
    cases modelEq
    rfl
  refine ⟨ex,?_⟩
  unfold FamilyIotaReads at data ⊢
  rwa [value,envEq]

theorem ordinaryStageAt {V : Type _} [SetTheory V] {xs prior final Γ Δ b a base}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (fallback : ∀ e ∈ b.entries, ∃ j,
      (auxiliaryNames xs base).constant e.constant.index = .num .anonymous j ∧
      base.find? ((auxiliaryNames xs base).constant e.constant.index) = none) : PublicFamilyStage s b Δ := by
  have vacant (e : Entry) (he : e ∈ b.entries) :
      s.env.find? ((auxiliaryNames xs base).constant e.constant.index) = none :=
    (s.scope _ (fresh e he)).trans (fallback e he).choose_spec.2
  have installName (e : Entry) (he : e ∈ b.entries) :
      let name := (auxiliaryNames xs base).constant e.constant.index
      reservedBasisNames.contains name = false ∧ litGuardNames.contains name = false ∧ natOpName name = false := by
    obtain ⟨j,num,_⟩ := fallback e he
    dsimp only
    rw [num]
    exact ⟨(PointInstallName.numeric j).basis,(PointInstallName.numeric j).literal,rfl⟩
  have rolesNone (e : Entry) (he : e ∈ b.entries) :
      Reserved.roles (canonical prior) b e.position = none := noReservedRoles ordinary _
  have pins : PinnedNames (.family b :: prior) (auxiliaryNames xs base) := fun _ _ hit keep =>
    historyNamesOnPrefix hist suffix _ hit (List.mem_append_left _ keep)
  cases step with
  | nonrecursive m h nd _ _ closed rhs =>
    by_cases zero : m.numIndices = 0
    · exact extendPlainFamilyReads s earlier h nd closed rhs
        (by simpa [h.single] using zero) vacant rolesNone installName pins
    · exact extendIndexedFamilyReads s earlier h nd closed rhs
        (by simpa [h.single] using Nat.pos_of_ne_zero zero) vacant rolesNone installName pins
  | recursive _ h nd _ _ closed rhs =>
    exact extendRecursiveFamilyReads s earlier h nd closed rhs vacant rolesNone installName pins
  | «mutual» _ h nd _ _ closed rhs =>
    exact extendMutualFamilyReads s earlier h nd closed rhs vacant rolesNone installName pins
  | empty _ h nd _ _ closed =>
    exact extendEmptyFamily (Reserved.annotations (canonical prior)) s earlier h nd closed
      vacant rolesNone installName pins
  | direct _ h nd _ _ closed =>
    exact extendDirectFamilyReads s earlier h nd closed vacant rolesNone installName pins
  | directRecursive _ h nd _ _ closed =>
    exact extendDirectRecursiveFamilyReads s earlier h nd closed vacant rolesNone installName pins

private theorem basisMemberName {xs prior final Γ Δ b m base} (keepCore : Keeps env base) (hist : Admits xs final)
    (suffix : (.family b :: prior) <:+ xs)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (member : m ∈ b.members)
    (name : m.former.name = eqName ∨ m.former.name = boolName ∨ m.former.name = natName ∨
      m.former.name = listName) :
    b.members = [m] ∧
      ((auxiliaryNames xs base).constant m.recursor.index = (eqName.str "rec") ∨
        (auxiliaryNames xs base).constant m.recursor.index = boolName.str "rec" ∨
        (auxiliaryNames xs base).constant m.recursor.index = (natName.str "rec") ∨
        (auxiliaryNames xs base).constant m.recursor.index = (listName.str "rec")) := by
  have shape : b.members = [m] ∧ m.recursor.name = m.former.name.str "rec" := by
    cases step with
    | «mutual» _ h _ _ _ _ _ => exact (ReservedEquality.blockMatchNotSeveral matched h.several).elim
    | nonrecursive m' h _ _ key _ _ | recursive m' h _ _ key _ _ =>
      have same := List.mem_singleton.mp (h.single ▸ member)
      exact ⟨same.symm ▸ h.single,same.symm ▸ key⟩
    | empty m' h _ _ key _ | direct m' h _ _ key _ | directRecursive m' h _ _ key _ =>
      have same := List.mem_singleton.mp (h.single ▸ member)
      exact ⟨same.symm ▸ h.single,same.symm ▸ key⟩
  have nd : ((Core.Admission.Declaration.family b).constants.map Prod.fst).Nodup := by
    simp only [Core.Admission.Declaration.constants,List.map_map,Function.comp_def]
    cases step <;> assumption
  have inBlock : (m.recursor.index,m.recursor.name) ∈ (Core.Admission.Declaration.family b).constants :=
    List.mem_map_of_mem (recEntry shape.1)
  have authentic : canonical (.family b :: prior) m.recursor.index = some m.recursor.name := by
    change (match (Core.Admission.Declaration.family b).constants.lookup m.recursor.index with
      | some key => if Reserved.blockMatches (canonical prior) b then some key else none
      | none => canonical prior m.recursor.index) = _
    simp only [lookupOfMem nd inBlock,matched,ite_true]
  have pin : m.recursor.name = (eqName.str "rec") ∨ m.recursor.name = boolName.str "rec" ∨
      m.recursor.name = (natName.str "rec") ∨ m.recursor.name = (listName.str "rec") := by
    rcases name with eq | bool | nat | list
    · exact .inl (shape.2.trans (congrArg (·.str "rec") eq))
    · exact .inr (.inl (shape.2.trans (congrArg (·.str "rec") bool)))
    · exact .inr (.inr (.inl (shape.2.trans (congrArg (·.str "rec") nat))))
    · exact .inr (.inr (.inr (shape.2.trans (congrArg (·.str "rec") list))))
  have live : (env.find? m.recursor.name).isSome = true := by
    rcases pin with eq | bool | nat | list
    · rw [eq]; rfl
    · rw [bool]; rfl
    · rw [nat]; rfl
    · rw [list]; rfl
  have named := historyNamesAtStored hist suffix base authentic (extendedBasisName keepCore live)
  exact ⟨shape.1,by simpa only [named] using pin⟩

/-- Install one protected family from the original checked basis.
An extended prelude can dispatch its additional protected families before calling this. -/
theorem publicBasisFamilyStep {V : Type _} [SetTheory V] {xs prior final Γ Δ b a base}
    (keepCore : Keeps env base) (hist : Admits xs final)
    (suffix : (.family b :: prior) <:+ xs) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (names : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (plain : ¬ ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (coverage : Covered (.family b))
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base) (keeps : Keeps base s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b := by
  have finish {m : Member} (member : m ∈ b.members)
      (name : m.former.name = eqName ∨ m.former.name = boolName ∨ m.former.name = natName ∨
        m.former.name = listName)
      (next : Nonempty (s.Extension (.family b :: prior) Δ)) :
      ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b := by
    obtain ⟨ex⟩ := next
    obtain ⟨one,key⟩ := basisMemberName keepCore hist suffix step matched member name
    exact ⟨ex,basisFamilyIotaReads ex.after.model.normalize one
      (fun key ci atBase => ex.keep key ci (keeps key ci (keepCore key ci atBase))) key⟩
  rcases coverage with ordinary | ⟨noRec,m,hm,eq | bool⟩ | ⟨isRec,m,hm,nat | list⟩
  · exact (plain ordinary).elim
  · exact finish hm (.inl eq) (replayEqAtExtension keepCore hist suffix s earlier fresh names step noRec hm eq matched)
  · exact finish hm (.inr (.inl bool)) (replayBoolAtExtension keepCore hist suffix s earlier fresh names step hm bool noRec matched)
  · exact finish hm (.inr (.inr (.inl nat))) (replayNatAtExtension keepCore hist suffix s earlier fresh names step isRec hm nat matched)
  · exact finish hm (.inr (.inr (.inr list))) (replayListAtExtension keepCore hist suffix s earlier fresh names step isRec hm list matched)

/-- Install every covered family with the readings needed by the public model. -/
theorem publicFamilyExtensionsThroughBasis {V : Type _} [SetTheory V] {xs final base}
    (keepCore : Keeps env base)
    (hist : Admits xs final) (coverage : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (a : Nat → List Nat → V)
    (plainInstall : ∀ {prior Γ Δ b}, (.family b :: prior) <:+ xs → Admits prior Γ →
      (∀ e ∈ b.entries, Fresh Γ e.constant.index) → NewNames prior (.family b) →
      FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ →
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) →
      ∀ s : HistoryModel V prior Γ (auxiliaryNames xs base) a base, Keeps base s.env → KeepsTables base s.env →
        ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b) :
    PublicFamilyExtensionsAt V xs a base := by
  intro prior Γ Δ b suffix earlier fresh names auth step s keeps tables
  have mem : Core.Admission.Declaration.family b ∈ xs := suffix.subset (.head _)
  by_cases plain : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames
  · exact plainInstall suffix earlier fresh names step plain s keeps tables
  obtain ⟨e,he,hp⟩ : ∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames :=
    Classical.byContradiction fun no => plain fun e he p => no ⟨e,he,p⟩
  have matched := auth e he hp
  exact publicBasisFamilyStep keepCore hist suffix earlier fresh names step matched plain (coverage b mem) s keeps

/-- Install families over the original basis when the auxiliary is unchanged. -/
theorem publicFamilyExtensions {V : Type _} [SetTheory V] {xs final}
    (hist : Admits xs final) (coverage : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (a : Nat → List Nat → V) :
    PublicFamilyExtensions V xs a := by
  apply publicFamilyExtensionsThroughBasis (fun _ _ h => h) hist coverage a
  intro prior Γ Δ b suffix priorAdmits fresh _ step plain s _ _
  exact finishStage s (ordinaryStageAt hist suffix s priorAdmits fresh step plain
    (plainNameCases hist suffix step plain))

end VLean.TermAdmission.SmallBasis
