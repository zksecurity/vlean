import Proof.Families.MutualCandidates
import Proof.Families.MutualCandidateReading
import Proof.Families.StoredEquation

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Total agreement outside all newly staged former names follows from
earlier agreement and the default interpretation at missing names. -/
theorem agreeOutsideMutualFormers (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    {M M' : ConLeche.Name → List Nat → V} (agree : AgreeOn E M M') (off : OffBase E M)
    (offF : OffBase (ConLeche.consBlockInds (mutualBlock b n normalized result)
      b.recursive (mutualDeclared b n) 0 E) M') :
    ∀ k, (blockFormerNames b n).contains k = false → M k = M' k := by
  intro k clear
  have found : (ConLeche.consBlockInds (mutualBlock b n normalized result)
      b.recursive (mutualDeclared b n) 0 E).find? k = E.find? k := by
    apply ConLeche.Semantics.consBlockInds_find?_of_ne
    intro cv hc eq
    obtain ⟨member,mem,rfl⟩ := List.mem_map.mp hc
    change n.constant member.former.index = k at eq
    have yes : (blockFormerNames b n).contains k = true := List.contains_iff_mem.mpr
      (List.mem_map.mpr ⟨member,mem,eq⟩)
    exact Bool.noConfusion (clear.symm.trans yes)
  cases hit : E.find? k with
  | none => exact (off _ hit).trans (offF _ (found.trans hit)).symm
  | some _ => exact agree _ (by rw [hit]; rfl)

/-- Retain each constructor's checked opening and its candidate typing
model before using those readings to build an accessibility bound. -/
theorem MutualFamily.prepared {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (injective : Function.Injective n.constant)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E model.M) (cover : LfpCover model []) :
    ∃ isorts : List (List ConLeche.Level), isorts.length = b.members.length ∧
      let d := BlockData.ofRun model.M (family.shape n) isorts
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      ∃ openings : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
          MutualOpening b L i b.members[i] b.members[i].ctors[j] (family.constructorLayout i j)
            (withTypes Γ b roles b.formers) n,
        (∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
          (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false) ∧
        ∀ vs, vs.length = (family.shape n).lps.length → ∀ ps, let φ := ConLeche.Level.assign d.lps vs
          FitsS (d.params φ) ps → ∀ X, InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
          ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
            Nonempty (MutualCandidateReading (openings i j) model.M (family.normalized n)
              (family.shape n).resSort isorts φ ps X) := by
  obtain ⟨isorts,len,indices,candidates⟩ := family.candidates fixed closed ctorClosed model ag owners scope
    fresh freshIndices noRole (b.formerNamesDistinct n injective indexNames) ordinary off cover
  let d := BlockData.ofRun model.M (family.shape n) isorts
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have order : OrderedBinders L.prefixVars := (orderedOfLocals (family.memberAt first).recursor.localOrder).left.left
  let openings := fun (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) =>
    Classical.choice ((family.constructorAt i j).mutualOpening i (List.getElem?_eq_getElem i.isLt)
      order n injective (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)))
  have noVars (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type.hasFvar = false :=
    translatedNoFvar _ (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)).1
  refine ⟨isorts,len,indices,openings,noVars,?_⟩
  intro vs length ps φ fits X sized i j
  obtain ⟨mF,agree,_,offF,_,old,stageF,atMember⟩ := candidates vs ps X fits sized
  have away := agreeOutsideMutualFormers b n (family.normalized n) (family.shape n).resSort agree off offF
  have literals := mutualFormerLiterals b n (family.normalized n) (family.shape n).resSort model
    (fun m hm => (ordinary m hm).2.1) mF agree off offF
  have mapped : (familyFormals b.numUniverses).map φ = vs := by
    change (familyFormals b.numUniverses).map (ConLeche.Level.assign (family.shape n).lps vs) = vs
    rw [family.shape_lps]
    exact map_assign_self (familyFormalsDistinct _) (by simpa only [family.shape_lps n] using length)
  have check := (family.memberAt first).former
  have firstFormed := formedShift (closed _ (List.getElem_mem first.isLt))
    (family.formed _ (List.getElem_mem first.isLt)) check.shift n mF old φ
  have firstOpening : Opens ann (withTypes Γ b roles b.formers) false 0
      (family.memberLayout first).shifted (L.params ++ (family.memberLayout first).indices)
      ((family.memberLayout first).paramDomains ++ (family.memberLayout first).indexDomains)
      (family.memberLayout first).terminal := by simpa [first] using check.telescope
  have shared := (firstOpening.sharedLocals mF
    (agreementsAtFormals (Γ := withTypes Γ b roles b.formers) stageF b.recFormals) firstFormed).take L.params.length
  rw [List.take_append_length] at shared
  refine ⟨⟨_,mF,stageF,formedShift (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt))
    (family.constructorAt i j).formed (openings i j).shift n mF stageF φ,shared,away,literals,?_,?_,?_⟩⟩
  · intro k hk
    rw [mapped]
    exact (atMember ⟨k,hk⟩).2.1
  · have fit := ((atMember i).2.2 j).1.fitsS_iff.mpr fits
    rwa [family.paramsCount]
  · dsimp only
    intro positive
    rw [family.paramsCount]
    exact ((atMember i).2.2 j).2 ps fits positive

end VLean.Core.Families
