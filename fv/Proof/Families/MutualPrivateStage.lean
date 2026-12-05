import Proof.Families.MutualInstallationCore
import Proof.Families.MutualPublication
import Proof.Families.RecursiveRevalue

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- A scratch model of a mutual block, retaining its fixed point and
head values. Building it does not assert an admission-history step. -/
structure MutualPrivateStage {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) {E : ConLeche.Env} (prior : EnvModel V E) where
  env : ConLeche.Env
  model : EnvModel V env
  installed : MutualInstallation family n E env
  agrees : AgreeOn E prior.M model.M
  offBase : OffBase env model.M
  isorts : List (List ConLeche.Level)
  blocks : model.lfpBlocks = (BlockData.ofRun prior.normalize.M (family.shape n) isorts).toLfp :: prior.lfpBlocks
  cover : LfpCover model []
  formerLeaf : ∀ i : Fin b.members.length,
    model.M (n.constant b.members[i].former.index) = (BlockData.ofRun prior.normalize.M (family.shape n) isorts).formerLeaf i
  ctorLeaf : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
    model.M (n.constant b.members[i].ctors[j].index) = ctorLeafAt (BlockData.ofRun prior.normalize.M (family.shape n) isorts) i j

/-- All shadow recursor values have the checked types before any public
restoration or publication is considered. -/
theorem MutualPrivateStage.recursorTyped {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (i : Fin b.members.length) : ConstTy s.model.M (recursiveRecursorInfo b b.members[i] n) :=
  s.model.const_ty _ _ (s.installed.recursors i)

/-- Every checked shadow equation holds in the scratch model. This law
can be transported once restoration of its type and body is established. -/
theorem MutualPrivateStage.ruleLaw {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) (φ : ConLeche.Name → Nat) :
    RecRuleLaw s.env s.model.M φ (n.constant b.members[i].recursor.index)
      (b.members[i].recursor.translate n b.recFormals) (b.recPrefix+b.members[i].numIndices) b.recPrefix
      b.members[i].isK (blockRule b n b.members[i].ctors[j]) :=
  s.model.laws.rec_rules φ _ _ _ _ _ _ (s.installed.recursors i) _
    (List.mem_map_of_mem (f := blockRule b n) (List.getElem_mem j.isLt))

/-- Constructor membership, at every fitting universe assignment, is
available without adding the scratch declarations to a history. -/
theorem MutualPrivateStage.constructorTyped {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
    ConstTy s.model.M (.ctorInfo (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses))
      b.numParams b.members[i].ctors[j].numFields (n.constant b.members[i].former.index)) :=
  s.model.const_ty _ _ (s.installed.ctors i j)

/-- Names of the scratch declarations, including their recursors. -/
def MutualPrivateStage.names {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (_ : MutualPrivateStage family n prior) : List ConLeche.Name :=
  b.entries.map (fun e => n.constant e.constant.index)

theorem MutualPrivateStage.lookupOff {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (k : ConLeche.Name) (outside : s.names.contains k = false) : s.env.find? k = E.find? k := by
  have none : ((mutualRecursorInfos b n).reverse ++ (family.ctorRecords n).reverse ++
      (family.formerRecords n).reverse).find? (fun ci => ci.name == k) = none := by
    apply List.find?_eq_none.mpr
    intro ci mem eq
    obtain ⟨e,he,name⟩ := family.recordOwners n ci mem
    have inside : k ∈ s.names := List.mem_map.mpr ⟨e,he,name.symm.trans (beq_iff_eq.mp eq)⟩
    have yes := List.contains_iff_mem.mpr inside
    rw [outside] at yes
    contradiction
  change s.env.consts.find? _ = E.consts.find? _
  rw [s.installed.records,List.find?_append,none]
  rfl

/-- Read missing scratch names in a selected public interpretation. All
stored private values and laws are retained. -/
noncomputable def MutualPrivateStage.publicValues {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (M : ConLeche.Name → List Nat → V) (k : ConLeche.Name) : List Nat → V :=
  if (s.env.find? k).isSome then s.model.M k else M k

theorem MutualPrivateStage.publicValues_agree {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (M : ConLeche.Name → List Nat → V) : AgreeOn s.env s.model.M (s.publicValues M) := by
  intro k hit
  simp only [MutualPrivateStage.publicValues,hit,ite_true]

theorem MutualPrivateStage.publicValues_away {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (M : ConLeche.Name → List Nat → V) (old : AgreeOn E prior.M M)
    (k : ConLeche.Name) (outside : s.names.contains k = false) : s.publicValues M k = M k := by
  unfold MutualPrivateStage.publicValues
  rw [s.lookupOff k outside]
  cases hit : E.find? k with
  | none => rfl
  | some ci =>
    simp only [Option.isSome_some,ite_true]
    have yes : (E.find? k).isSome = true := by rw [hit]; rfl
    exact (s.agrees k yes).symm.trans (old k yes)

/-- The selected public values at missing names form a model of the same
scratch environment, with exactly the same recorded blocks. -/
noncomputable def MutualPrivateStage.withPublicValues {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (M : ConLeche.Name → List Nat → V) : EnvModel V s.env :=
  revalueModel s.model (s.publicValues M) (s.publicValues_agree M)

theorem MutualPrivateStage.withPublicValues_blocks {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (M : ConLeche.Name → List Nat → V) : (s.withPublicValues M).lfpBlocks = s.model.lfpBlocks := rfl

theorem MutualPrivateStage.withPublicValues_stored {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (M : ConLeche.Name → List Nat → V) {k : ConLeche.Name} {ci : ConLeche.ConstantInfo}
    (stored : s.env.find? k = some ci) : (s.withPublicValues M).M k = s.model.M k := by
  exact (s.publicValues_agree M k (by rw [stored]; rfl)).symm

theorem MutualPrivateStage.withPublicValues_cover {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior)
    (M : ConLeche.Name → List Nat → V) : LfpCover (s.withPublicValues M) [] :=
  s.cover.ofLfpBlocks (s.withPublicValues_blocks M)

theorem MutualPrivateStage.recorded {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E : ConLeche.Env} {prior : EnvModel V E} (s : MutualPrivateStage family n prior) :
    (BlockData.ofRun prior.normalize.M (family.shape n) s.isorts).toLfp ∈ s.model.lfpBlocks :=
  s.blocks ▸ List.mem_cons_self

/-- Install the mutual certificate as a private semantic stage. The
normalization supplies total agreement away from its stored names. -/
theorem MutualFamily.privateStage {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ) (n : Names) (injective : Function.Injective n.constant)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (bodies : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (cover : LfpCover m []) (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (rolesNone : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : ∀ e ∈ b.entries, let name := n.constant e.constant.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false) :
    Nonempty (MutualPrivateStage family n m) := by
  obtain ⟨isorts,out,inst,agree,blocks,coverF,formers,ctors⟩ :=
    family.installMutualCore fixed n injective indexNames types bodies m ag owners closure cover fresh rolesNone ordinary
  have atStored (k : ConLeche.Name) (ci) (found : (mutualRecursorEnv (family.carrierEnv n E) b n).find? k = some ci) : out.M k = out.normalize.M k :=
    out.normalize_agree k (by rw [found]; rfl)
  refine ⟨⟨_,out.normalize,inst,?_,out.normalize_offBase,isorts,?_,
    coverF.ofLfpBlocks out.normalize_lfpBlocks,?_,?_⟩⟩
  · intro k hit
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    exact (agree k hit).trans (atStored k ci (inst.previous k ci found))
  · rw [out.normalize_lfpBlocks,blocks]
  · intro i
    exact (atStored _ _ (inst.formers i)).symm.trans (formers i)
  · intro i j
    exact (atStored _ _ (inst.ctors i j)).symm.trans (ctors i j)

end VLean.Core.Families
