import Proof.Families.MutualIotaModel
import Proof.Families.MutualRuleExtra
import Proof.Families.MutualFit
import Proof.Families.MutualEquationDenoted

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The iota law, the extra laws and the fit of constructor `j` of member
`i` in the model of all recursors. -/
theorem MutualFamily.ruleFacts {ann Γ b L roles} (family : MutualFamily roles ann Γ b L)
    (n : Names) (injective : Function.Injective n.constant)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length), MutualBranchReadout family n i j)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (fixed : withColumns Γ b roles = Γ)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : ∀ k : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[k].recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].ctors[j].rhs)
    {E C F : ConLeche.Env} (m₀ : EnvModel V E) (m : EnvModel V C) (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n C)
    (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (base : OffBase E m₀.M) (cover : LfpCover m₀ [])
    (recorded : (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (foundFormers : ∀ k : Fin b.members.length, C.find? (n.constant b.members[k].former.index) = some
      (.indInfo (b.members[k].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) k b.recursive)))
    (own : LfpOwn C (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp)
    (split : ∀ ψ, (mutualRecursorFamily m _ recorded ψ (mutualRecursorTypes b n) (b.motiveUniverse n ψ)
      (mutualBranchCalls branches m₀.M ψ)).Split)
    (extended : EnvExtS C F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn C m.M M)
    (agreeBase : AgreeOn E m₀.M M) (literals : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = M c)
    (leaf : ∀ (t : Nat) (ht : t < b.members.length) (vals : List Nat), let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant b.members[t].recursor.index) vals =
        ((mutualRecursorFamily m _ recorded ψ (mutualRecursorTypes b n) (b.motiveUniverse n ψ)
          (mutualBranchCalls branches m₀.M ψ)).fam (split ψ)).leaf t)
    (stored : C.find? (n.constant b.members[i].ctors[j].index) = some (.ctorInfo
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)) b.numParams
      b.members[i].ctors[j].numFields (n.constant b.members[i].former.index)))
    (resolved : (b.members[i].recursor.translate n b.recFormals).type.constsResolve C = true)
    (graded : ∀ (k : Fin b.members.length) ψ,
      WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[k].recursor.translate n b.recFormals).type)
    (wf : ConLeche.EnvWF F)
    (φ : ConLeche.Name → Nat) :
    let cv := b.members[i].recursor.translate n b.recFormals
    let mI := b.recPrefix+b.members[i].numIndices
    let rl := blockRule b n b.members[i].ctors[j]
    GenIotaLaw F M φ cv.name cv mI b.recPrefix rl ∧
      RecRuleExtra F M φ cv.name cv mI b.recPrefix b.members[i].isK rl ∧
      RecRuleFit F M φ cv mI b.recPrefix rl := by
  intro cv' mI' rl'
  let D := (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp
  let cv := b.members[i].recursor.translate n b.recFormals
  let rl := blockRule b n b.members[i].ctors[j]
  have iota := family.iota n injective branches i j fc cc fixed ctorClosed rc rhsClosed m₀ m isorts initial old
    formers owners closure noRole fresh freshIndices indexNames ordinary base cover recorded foundFormers own split
    extended agree agreeBase literals leaf stored resolved graded φ
  have hc : i.val < D.k := by change i.val < (family.shape n).k; rw [family.shape_k]; exact i.isLt
  have rp : b.recPrefix = mutualRecursorPrefix D :=
    (mutualBlock_prefix b n (family.normalized n) (family.shape n).resSort m₀.M isorts).symm
  have ni : b.members[i].numIndices = D.nIdx i := (family.shape_member n i).2.symm
  have typeAt : mutualRecursorTypes b n i = cv.type := by simp [mutualRecursorTypes,i.isLt,cv]
  have definedR : cv.type.allLevelParamsDefined cv.levelParams = true :=
    templateLevels n b.recFormals b.members[i].recursor.type (b.recArity ▸ (rc i).2.2)
  obtain ⟨ds,result⟩ := family.resultType i n
  have resultD : cv.type.stripPis (mutualRecursorPrefix D + D.nIdx i + 1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (mutualRecursorPrefix D + D.nIdx i - (D.nP + i.val)))
        (ConLeche.structPsAt 1 (D.nIdx i))) (.bvar 0)) := by
    rw [← rp,← ni]; exact result
  have ordinal : j.val < D.nctors i := by
    change j.val < (blkMem (family.shape n) i).ctors.length
    rw [family.shape_ctorCount n i.isLt]; exact j.isLt
  have ct := family.shape_ctor n i.isLt j.isLt
  have lps (q) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ (family.shape n).lps at hq
    rw [family.shape_lps] at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have notK : b.members[i].isK = false := (family.memberAt i).notK
  have extra := mutualRuleExtra m D recorded (mutualRecursorTypes b n) (b.motiveUniverse n)
    (fun ψ => mutualBranchCalls branches m₀.M ψ) cv i hc typeAt extended wf agree own resolved definedR resultD
    split φ (rl := rl) ordinal (congrArg (·.1.name) ct).symm (congrArg Prod.snd ct).symm rfl lps notK (by
      change GenIota F M φ cv.name cv (mutualRecursorPrefix D + D.nIdx i) (mutualRecursorPrefix D) rl
      rw [← rp,← ni]; exact iota)
  have former := foundFormers i
  simp only [Fin.getElem_fin] at former
  have fit := family.ruleFit fc (family.replayed fixed fc m₀ initial owners closure fresh noRole) n i j cc (rc i)
    m₀ m isorts initial old formers recorded own (mutualRecursorTypes b n) typeAt
    (fun ψ => mutualBranchCalls branches m₀.M ψ) split stored (foundFormers i) resolved definedR (graded i)
    extended agree φ
  refine ⟨iota,?_,fit⟩
  show RecRuleExtra F M φ cv.name cv (b.recPrefix+b.members[i].numIndices) b.recPrefix b.members[i].isK rl
  rw [rp,ni]; exact extra

/-- The rule law of constructor `j` of member `i` in the model of all
recursors: its iota law, its extra laws, its fit and the denotation of its
right-hand side, which may call any member's recursor. -/
theorem MutualFamily.ruleLaw {ann Γ b L roles} (family : MutualFamily roles ann Γ b L)
    (n : Names) (injective : Function.Injective n.constant)
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length), MutualBranchReadout family n i j)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length)
    (fc : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (cc : Closed b.numUniverses b.members[i].ctors[j].type)
    (fixed : withColumns Γ b roles = Γ)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (rc : ∀ k : Fin b.members.length, Closed (b.numUniverses+b.large.toNat) b.members[k].recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) b.members[i].ctors[j].rhs)
    {E C F : ConLeche.Env} (m₀ : EnvModel V E) (m : EnvModel V C) (isorts : List (List ConLeche.Level))
    (initial : Agreements Γ.1 Γ.2 n E) (old : Agreements Γ.1 Γ.2 n C)
    (formers : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n C)
    (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun c => (E.find? (n.constant c)).isSome = true))
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (base : OffBase E m₀.M) (cover : LfpCover m₀ [])
    (recorded : (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp ∈ m.lfpBlocks)
    (foundFormers : ∀ k : Fin b.members.length, C.find? (n.constant b.members[k].former.index) = some
      (.indInfo (b.members[k].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) k b.recursive)))
    (own : LfpOwn C (BlockData.ofRun m₀.M (family.shape n) isorts).toLfp)
    (split : ∀ ψ, (mutualRecursorFamily m _ recorded ψ (mutualRecursorTypes b n) (b.motiveUniverse n ψ)
      (mutualBranchCalls branches m₀.M ψ)).Split)
    (extended : EnvExtS C F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn C m.M M)
    (agreeBase : AgreeOn E m₀.M M) (literals : ∀ c ∈ ConLeche.litGuardNames, m₀.M c = M c)
    (leaf : ∀ (t : Nat) (ht : t < b.members.length) (vals : List Nat), let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant b.members[t].recursor.index) vals =
        ((mutualRecursorFamily m _ recorded ψ (mutualRecursorTypes b n) (b.motiveUniverse n ψ)
          (mutualBranchCalls branches m₀.M ψ)).fam (split ψ)).leaf t)
    (stored : C.find? (n.constant b.members[i].ctors[j].index) = some (.ctorInfo
      (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)) b.numParams
      b.members[i].ctors[j].numFields (n.constant b.members[i].former.index)))
    (resolved : (b.members[i].recursor.translate n b.recFormals).type.constsResolve C = true)
    (graded : ∀ (k : Fin b.members.length) ψ,
      WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (b.members[k].recursor.translate n b.recFormals).type)
    (wf : ConLeche.EnvWF F)
    (ty : ∀ t : Fin b.members.length, ConstTy M (recursiveRecursorInfo b b.members[t] n))
    (φ : ConLeche.Name → Nat) :
    RecRuleLaw F M φ (n.constant b.members[i].recursor.index) (b.members[i].recursor.translate n b.recFormals)
      (b.recPrefix+b.members[i].numIndices) b.recPrefix b.members[i].isK (blockRule b n b.members[i].ctors[j]) := by
  obtain ⟨iota,extra,fit⟩ := family.ruleFacts n injective branches i j fc cc fixed ctorClosed rc rhsClosed m₀ m isorts initial old formers owners closure noRole fresh freshIndices indexNames ordinary base cover recorded foundFormers own split extended agree agreeBase literals leaf stored resolved graded wf φ
  apply recRuleLawS_of (Nat.le_add_right ..) _ iota extra fit
  intro us len
  refine ⟨?_,fun _ _ nested => nomatch nested⟩
  have defined : (blockRule b n b.members[i].ctors[j]).rhs.allLevelParamsDefined
      (b.members[i].recursor.translate n b.recFormals).levelParams = true :=
    templateLevels n _ _ (b.recArity ▸ rhsClosed.2.2)
  apply (WD_instLevels_assign len defined ConLeche.ρ₀).mpr
  exact (branches i j).equationDenotedOfConstTy rc rhsClosed ty _

end VLean.Core.Families
