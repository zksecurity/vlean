import Proof.TermAdmission.PublicHistoryFold
import Proof.TermAdmission.BasisPublicReads
import Proof.Families.FamilyIotaWiring

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families CoreSoundness
open ConLeche ConLeche.SetTheory ConLeche.Model ConLeche.Sem

/-- The extra recursor readings returned by a freshly installed family. -/
def PublicFamilyStage {V : Type _} [SetTheory V] {prior before n a}
    (s : HistoryModel V prior before n a env) (b : Block) (after : Context) : Prop :=
  ∃ (E : Env) (m : EnvModel V E),
    Keeps s.env E ∧ AgreeOn s.env s.model.M m.M ∧ LfpCover m [] ∧
    Agreements after.1 after.2 n E ∧ StoresFamily n E b ∧
    (∀ i, Fresh after i → Fresh before i ∧ E.find? (n.constant i) = s.env.find? (n.constant i)) ∧
    PinnedNames (.family b :: prior) n ∧ FamilyIotaReads m n b

private theorem finishStage {V : Type _} [SetTheory V] {prior before n a b after}
    (s : HistoryModel V prior before n a env) (stage : PublicFamilyStage s b after) :
    ∃ ex : s.Extension (.family b :: prior) after, FamilyIotaReads ex.after.model.normalize n b := by
  obtain ⟨E,m,keep,agree,cover,ag,stored,unpublished,pins,reads⟩ := stage
  obtain ⟨ex,envEq,modelEq⟩ := s.familyExtension m keep agree cover ag stored unpublished pins
  have data := reads.extend stored (F := E) (m' := m.normalize) (fun _ _ h => h) m.normalize_agree
  have value : ex.after.model.normalize.M = m.normalize.M := by
    cases envEq
    cases modelEq
    rfl
  refine ⟨ex,?_⟩
  unfold FamilyIotaReads at data ⊢
  rwa [value,envEq]

/-- The non-specialized recursive certificates in the public fold. -/
def HasGeneralRecursiveCertificate (roles : Roles) (ann : Nat → Option Nat)
    (before : Context) (b : Block) : Prop :=
  (∃ m, RecursiveMember roles ann (withColumns before b roles) b m) ∨
  ∃ layout, MutualFamily roles ann (withColumns before b roles) b layout

/-- The local reading obligations of the recursive and mutual installers. -/
def GeneralRecursivePublicStages (V : Type _) [SetTheory V] (xs : List Core.Admission.Declaration)
    (a : Nat → List Nat → V) : Prop :=
  ∀ {prior before after b} (s : HistoryModel V prior before (basisNames xs) a env),
    (.family b :: prior) <:+ xs → Admits prior before →
    (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) →
    FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) before b after →
    HasGeneralRecursiveCertificate (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) before b →
    (∀ e ∈ b.entries, s.env.find? ((basisNames xs).constant e.constant.index) = none) →
    (∀ e ∈ b.entries, Reserved.roles (canonical prior) b e.position = none) →
    (∀ e ∈ b.entries, let key := (basisNames xs).constant e.constant.index
      reservedBasisNames.contains key = false ∧ litGuardNames.contains key = false ∧ natOpName key = false) →
    PinnedNames (.family b :: prior) (basisNames xs) → PublicFamilyStage s b after

private theorem ordinaryStage {V : Type _} [SetTheory V] {xs prior final Γ Δ b a}
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (basisNames xs) a env) (earlier : Admits prior Γ)
    (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (ordinary : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames)
    (general : GeneralRecursivePublicStages V xs a) : PublicFamilyStage s b Δ := by
  have noMatch : Reserved.blockMatches (canonical prior) b = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨e,he,hp⟩ := matchedProtected hit
    exact ordinary e he hp
  have absent (e : Entry) (he : e ∈ b.entries) : canonical (.family b :: prior) e.constant.index = none := by
    have mem : (e.constant.index,e.constant.name) ∈ (Core.Admission.Declaration.family b).constants :=
      List.mem_map_of_mem he
    cases hit : (Core.Admission.Declaration.family b).constants.lookup e.constant.index with
    | none =>
      have bad := List.lookup_eq_none_iff.mp hit _ mem
      simp at bad
    | some name => simp [canonical,hit,noMatch]
  have fallback (e : Entry) (he : e ∈ b.entries) : ∃ j,
      (basisNames xs).constant e.constant.index = .num .anonymous j ∧
      env.find? ((basisNames xs).constant e.constant.index) = none := by
    have live : (e.constant.index,e.constant.name) ∈ historyEntries (.family b :: prior) :=
      List.mem_append_left _ (List.mem_map_of_mem he)
    rcases historyNameCases hist suffix live env with ⟨key,hit,_,_⟩ | off
    · rw [absent e he] at hit
      contradiction
    · exact off
  have vacant (e : Entry) (he : e ∈ b.entries) :
      s.env.find? ((basisNames xs).constant e.constant.index) = none :=
    (s.scope _ (fresh e he)).trans (fallback e he).choose_spec.2
  have installName (e : Entry) (he : e ∈ b.entries) :
      let name := (basisNames xs).constant e.constant.index
      reservedBasisNames.contains name = false ∧ litGuardNames.contains name = false ∧ natOpName name = false := by
    obtain ⟨j,num,_⟩ := fallback e he
    dsimp only
    rw [num]
    exact ⟨(PointInstallName.numeric j).basis,(PointInstallName.numeric j).literal,rfl⟩
  have rolesNone (e : Entry) (he : e ∈ b.entries) :
      Reserved.roles (canonical prior) b e.position = none := noReservedRoles ordinary _
  have pins : PinnedNames (.family b :: prior) (basisNames xs) := fun _ _ hit keep =>
    historyNamesOnPrefix hist suffix _ hit (List.mem_append_left _ keep)
  have readGeneral (certificate : HasGeneralRecursiveCertificate (Reserved.roles (canonical prior))
      (Reserved.annotations (canonical prior)) Γ b) : PublicFamilyStage s b Δ :=
    general s suffix earlier ordinary step certificate vacant rolesNone installName pins
  cases step with
  | nonrecursive m h nd _ _ closed rhs =>
    by_cases zero : m.numIndices = 0
    · exact extendPlainFamilyReads s earlier h nd closed rhs
        (by simpa [h.single] using zero) vacant rolesNone installName pins
    · exact extendIndexedFamilyReads s earlier h nd closed rhs
        (by simpa [h.single] using Nat.pos_of_ne_zero zero) vacant rolesNone installName pins
  | recursive m h _ _ _ _ _ => exact readGeneral (.inl ⟨m,h⟩)
  | «mutual» layout h _ _ _ _ _ => exact readGeneral (.inr ⟨layout,h⟩)
  | empty _ h nd _ _ closed =>
    exact extendEmptyFamily (Reserved.annotations (canonical prior)) s earlier h nd closed
      vacant rolesNone installName pins
  | direct _ h nd _ _ closed =>
    exact extendDirectFamilyReads s earlier h nd closed vacant rolesNone installName pins
  | directRecursive _ h nd _ _ closed =>
    exact extendDirectRecursiveFamilyReads s earlier h nd closed vacant rolesNone installName pins

private theorem basisMemberName {xs prior final Γ Δ b m} (hist : Admits xs final)
    (suffix : (.family b :: prior) <:+ xs)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (member : m ∈ b.members)
    (name : m.former.name = eqName ∨ m.former.name = boolName ∨ m.former.name = natName) :
    b.members = [m] ∧
      ((basisNames xs).constant m.recursor.index = (eqName.str "rec") ∨
        (basisNames xs).constant m.recursor.index = boolName.str "rec" ∨
        (basisNames xs).constant m.recursor.index = (natName.str "rec")) := by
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
  have pin : m.recursor.name = (eqName.str "rec") ∨ m.recursor.name = boolName.str "rec" ∨ m.recursor.name = (natName.str "rec") := by
    rcases name with eq | bool | nat
    · exact .inl (shape.2.trans (congrArg (·.str "rec") eq))
    · exact .inr (.inl (shape.2.trans (congrArg (·.str "rec") bool)))
    · exact .inr (.inr (shape.2.trans (congrArg (·.str "rec") nat)))
  have live : (env.find? m.recursor.name).isSome = true := by
    rcases pin with eq | bool | nat
    · rw [eq]; rfl
    · rw [bool]; rfl
    · rw [nat]; rfl
  have named := historyNamesAtStored hist suffix env authentic live
  exact ⟨shape.1,by simpa only [named] using pin⟩

/-- All nonrecursive, direct and basis cases are handled here. Only the
general recursive and mutual installers supply additional local readings. -/
theorem publicFamilyExtensions {V : Type _} [SetTheory V] {xs final}
    (hist : Admits xs final) (coverage : ∀ b, Core.Admission.Declaration.family b ∈ xs → Covered (.family b))
    (a : Nat → List Nat → V) (general : GeneralRecursivePublicStages V xs a) :
    PublicFamilyExtensions V xs a := by
  intro prior Γ Δ b suffix earlier fresh names auth step s keeps
  have mem : Core.Admission.Declaration.family b ∈ xs := suffix.subset (.head _)
  by_cases plain : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames
  · exact finishStage s (ordinaryStage hist suffix s earlier fresh step plain general)
  obtain ⟨e,he,hp⟩ : ∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames :=
    Classical.byContradiction fun no => plain fun e he p => no ⟨e,he,p⟩
  have matched := auth e he hp
  have finish {m : Member} (member : m ∈ b.members)
      (name : m.former.name = eqName ∨ m.former.name = boolName ∨ m.former.name = natName)
      (next : Nonempty (s.Extension (.family b :: prior) Δ)) :
      ∃ ex : s.Extension (.family b :: prior) Δ, FamilyIotaReads ex.after.model.normalize (basisNames xs) b := by
    obtain ⟨ex⟩ := next
    obtain ⟨one,key⟩ := basisMemberName hist suffix step matched member name
    exact ⟨ex,basisFamilyIotaReads ex.after.model.normalize one
      (fun key ci atBase => ex.keep key ci (keeps key ci atBase)) key⟩
  rcases coverage b mem with ordinary | ⟨noRec,m,hm,eq | bool⟩ | ⟨isRec,m,hm,nat⟩
  · exact (plain ordinary).elim
  · exact finish hm (.inl eq) (replayEqExtension hist suffix s earlier fresh names step noRec hm eq matched)
  · exact finish hm (.inr (.inl bool)) (replayBoolExtension hist suffix s earlier fresh names step hm bool noRec matched)
  · exact finish hm (.inr (.inr nat)) (replayNatExtension hist suffix s earlier fresh names step isRec hm nat matched)

end VLean.TermAdmission.SmallBasis
