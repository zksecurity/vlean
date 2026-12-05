import Proof.Families.MutualParameterEquality
import Proof.Families.MutualFormerRead
import Proof.Families.MutualFormerStage

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem Block.formerEntry_mem (b : Block) {i : Nat} (h : i < b.members.length) :
    (⟨b.members[i].former,.former i,b.numUniverses⟩ : Entry) ∈ b.entries := by
  apply List.mem_append_left _ (List.mem_append_left _ _)
  simp only [Block.formers,List.mem_map]
  exact ⟨(b.members[i],i),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h),rfl⟩

/-- Stage every former of a mutual family at its carrier leaf in the one
block datum, for any chosen index sorts. -/
theorem MutualFamily.installCarrierFormers {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n : Names} {E : ConLeche.Env} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (injective : Function.Injective n.constant)
    (distinct : (b.members.map (·.former.index)).Nodup)
    (reserved : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (literal : ∀ member ∈ b.members,
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    (operation : ∀ member ∈ b.members, ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E model.M) (cover : LfpCover model [])
    (isorts : List (List ConLeche.Level)) :
    let p := family.shape n
    let d := BlockData.ofRun model.M p isorts
    let EF := ConLeche.consBlockInds p b.recursive (mutualDeclared b n) 0 E
    let ΓF := withTypes Γ b roles b.formers
    ∃ mF : EnvModel V EF, AgreeOn E model.M mF.M ∧ mF.lfpBlocks = model.lfpBlocks ∧ OffBase EF mF.M ∧
      LfpCover mF p.memberNames ∧ CoreSoundness.Agreements ΓF.1 ΓF.2 n EF ∧
      ∀ (i : Nat) (h : i < b.members.length),
        EF.find? (n.constant b.members[i].former.index) =
          some (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
            (ConLeche.blockCapsAt p i b.recursive)) ∧
        mF.M (n.constant b.members[i].former.index) = d.formerLeaf i := by
  intro p d EF ΓF
  have names : (b.members.map fun member => n.constant member.former.index).Nodup := by
    have mapped := List.Pairwise.map (S := (· ≠ ·)) n.constant (fun _ _ ne eq => ne (injective eq)) distinct
    rwa [List.map_map] at mapped
  have freshMember : ∀ member ∈ b.members, E.find? (n.constant member.former.index) = none := by
    intro member mem
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem
    exact fresh _ (b.formerEntry_mem h)
  have lps : d.lps = familyFormals b.numUniverses := family.shape_lps n
  have kd {i : Nat} (h : i < b.members.length) : i < d.k := by
    change i < (family.shape n).k; rw [family.shape_k n]; exact h
  apply installMutualFormers n (family.normalized n) _ family.formed closed model ag owners freshIndices
    noRole names freshMember reserved literal operation off cover (fun i => d.formerLeaf i)
  intro i h vs len
  let ψ := ConLeche.Level.assign (familyFormals b.numUniverses) vs
  have read := family.formerRead fixed closed model ag owners scope fresh noRole isorts ⟨i,h⟩ ψ
  dsimp only at read
  simp only [Fin.getElem_fin] at read
  change d.formerLeaf i vs ∈ˢ evalS model.M ψ _
  rw [read]
  have hT := family.parsTeleEq fixed closed model ag owners scope fresh noRole isorts ⟨i,h⟩ ψ
  have mem := BlockData.formerLeaf_mem (d := d) (kd h) vs (T := d.pars i ψ) (by
    rw [lps]; exact hT)
  rw [lps] at mem
  exact mem

end VLean.Core.Families
