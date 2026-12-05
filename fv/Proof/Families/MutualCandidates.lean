import Proof.Families.MutualFormerBounds
import Proof.Families.MutualFormerRead
import Proof.Families.MutualCandidateStage
import Proof.Families.MutualEntries
import Proof.Families.CarrierAgreements
import Proof.Families.IndexedFields
import Proof.Families.MutualFixedPointFields

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Adding the block's fresh formers preserves every earlier lookup and
structure table. -/
theorem mutualFormerKeeps (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) (E : ConLeche.Env)
    (fresh : ∀ member ∈ b.members, E.find? (n.constant member.former.index) = none) :
    let F := ConLeche.consBlockInds (mutualBlock b n normalized result) b.recursive (mutualDeclared b n) 0 E
    (∀ k ci, E.find? k = some ci → F.find? k = some ci) ∧
      ∀ k, (E.find? k).isSome = true → F.findTable? k = E.findTable? k := by
  intro F
  have keep (k) (hit : (E.find? k).isSome = true) : F.find? k = E.find? k := by
    apply ConLeche.Semantics.consBlockInds_find?_of_ne
    intro cv hc eq
    obtain ⟨member,mem,rfl⟩ := List.mem_map.mp hc
    change n.constant member.former.index = k at eq
    rw [← eq,fresh _ mem] at hit
    contradiction
  refine ⟨fun k ci hit => (keep k (by rw [hit]; rfl)).trans hit,?_⟩
  intro k hit
  simp only [ConLeche.Env.findTable?,keep k hit,F,consBlockInds_tables]

variable {V : Type _} [ConLeche.SetTheory V]

/-- The fresh former names leave the literal guard values unchanged. -/
theorem mutualFormerLiterals (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) {E : ConLeche.Env} (m : EnvModel V E)
    (literal : ∀ member ∈ b.members,
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    (out : EnvModel V (ConLeche.consBlockInds (mutualBlock b n normalized result)
      b.recursive (mutualDeclared b n) 0 E))
    (agree : AgreeOn E m.M out.M) (off : OffBase E m.M)
    (offF : OffBase (ConLeche.consBlockInds (mutualBlock b n normalized result)
      b.recursive (mutualDeclared b n) 0 E) out.M) :
    ∀ k ∈ ConLeche.litGuardNames, m.M k = out.M k := by
  intro k hk
  have found : (ConLeche.consBlockInds (mutualBlock b n normalized result)
      b.recursive (mutualDeclared b n) 0 E).find? k = E.find? k := by
    apply ConLeche.Semantics.consBlockInds_find?_of_ne
    intro cv hc eq
    obtain ⟨member,mem,rfl⟩ := List.mem_map.mp hc
    change n.constant member.former.index = k at eq
    have no := literal member mem
    rw [eq] at no
    exact (Bool.noConfusion (no.symm.trans (List.contains_iff_mem.mpr hk)))
  cases hit : E.find? k with
  | none => exact (off _ hit).trans (offF _ (found.trans hit)).symm
  | some _ => exact agree _ (by rw [hit]; rfl)

/-- A checked mutual block can be read at every sized candidate. All
members share the same parameter fits and use the same staged model. -/
theorem MutualFamily.candidates {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (distinct : (b.members.map fun member => n.constant member.former.index).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E model.M) (cover : LfpCover model []) :
    let p := family.shape n
    let EF := ConLeche.consBlockInds p b.recursive (mutualDeclared b n) 0 E
    let ΓF := withTypes Γ b roles b.formers
    ∃ isorts : List (List ConLeche.Level), isorts.length = b.members.length ∧
      let d := BlockData.ofRun model.M p isorts
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      ∀ vs ps X, let φ := ConLeche.Level.assign d.lps vs
        FitsS (d.params φ) ps → InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∃ mF : EnvModel V EF, AgreeOn E model.M mF.M ∧ mF.lfpBlocks = model.lfpBlocks ∧
          OffBase EF mF.M ∧ LfpCover mF p.memberNames ∧
          CoreSoundness.Agreements Γ.1 Γ.2 n EF ∧ CoreSoundness.Agreements ΓF.1 ΓF.2 n EF ∧
          ∀ i : Fin b.members.length,
            EF.find? (n.constant b.members[i].former.index) =
              some (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
                (ConLeche.blockCapsAt p i b.recursive)) ∧
            appList (mF.M (n.constant b.members[i].former.index) vs) ps = d.toLfp.holeVal φ ps X i ∧
            ∀ j : Fin b.members[i].ctors.length,
              let T := (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type
              TeleEq (teleS mF.M φ b.numParams T) (d.params φ) ∧
                ∀ qs, FitsS (d.params φ) qs → (∃ η, d.w η ≠ 0) →
                  TeleIn (d.w φ) (evalTele mF.M φ ConLeche.σ₀ b.members[i].ctors[j].numFields
                    (pushList qs ConLeche.ρ₀) (piBody b.numParams T)) := by
  intro p EF ΓF
  obtain ⟨isorts,len,bounds⟩ := family.indexBounds fixed closed model ag owners scope fresh noRole
  let d := BlockData.ofRun model.M p isorts
  refine ⟨isorts,len,bounds,?_⟩
  have vacant (member) (mem : member ∈ b.members) : E.find? (n.constant member.former.index) = none := by
    obtain ⟨i,hi⟩ := List.getElem?_of_mem mem
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact fresh _ (b.formerEntryAt ⟨i,lt⟩)
  have keeps := mutualFormerKeeps b n (family.normalized n) p.resSort E vacant
  have old := earlierAgreements ag owners keeps.1 keeps.2
  intro vs ps X φ fits sized
  obtain ⟨mF,agree,blocks,offF,coverF,stageF,atMember⟩ := stageSelectedMutualFormers n
    (family.normalized n) p.resSort isorts family.formed closed model
    (fun i hi ψ => by simpa only [Fin.getElem_fin,p,MutualFamily.shape,mutualBlock] using
      family.formerRead fixed closed model ag owners scope fresh noRole isorts ⟨i,hi⟩ ψ)
    ag owners freshIndices noRole distinct vacant
    (fun m hm => (ordinary m hm).1) (fun m hm => (ordinary m hm).2.1)
    (fun m hm => (ordinary m hm).2.2) off cover vs ps X sized
  have literals := mutualFormerLiterals b n (family.normalized n) p.resSort model
    (fun m hm => (ordinary m hm).2.1) mF agree off offF
  refine ⟨mF,agree,blocks,offF,coverF,old,stageF,?_⟩
  intro i
  obtain ⟨found,atParams⟩ := atMember i i.isLt
  refine ⟨found,atParams ?_,?_⟩
  · exact (family.parsFit fixed closed model ag owners scope fresh noRole isorts i
      (by change i.val < p.k; rw [family.shape_k]; exact i.isLt) φ ps).mpr fits
  · intro j
    exact family.fixedPointFields fixed closed ctorClosed model mF ag owners scope fresh noRole old stageF
      agree literals isorts i j φ

end VLean.Core.Families
