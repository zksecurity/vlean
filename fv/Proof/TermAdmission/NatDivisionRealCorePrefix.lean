/- Install the core equality, Bool, and indexed Nat helpers in the
   axiom-free division history. Every point uses its exported value. -/
import Proof.TermAdmission.NatDivisionRealBasis
import Proof.TermAdmission.NatDivisionRealCore
import Proof.TermAdmission.NatDivisionRealOrder
import Proof.TermAdmission.ExportedRfl

set_option autoImplicit false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatDivRealCorePrefix
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatDivRealBasis (belowPrior belowContext reachesBelow)

local macro "readSlot" : tactic => `(tactic|
  repeat' first
  | assumption | rfl
  | exact .inr ⟨rfl,rfl,rfl⟩
  | exact .inr ⟨rfl,rfl⟩
  | exact .inr ⟨_,.head _,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  | apply Or.inl)

abbrev rflPoint := ExportedRfl.point 397
abbrev rflPrior := .point rflPoint :: belowPrior
abbrev rflContext := publishPoint belowContext rflPoint

theorem reachesRfl : Admits rflPrior rflContext :=
  .point reachesBelow (freshName (by decide)) (ExportedRfl.step (by readSlot) (by readSlot)
    (freshIndex reachesBelow (by decide)) (fun h => ((by decide : rflPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev casesEqPoint := NatProofEqCasesOn.point 953
abbrev casesEqPrior := .point casesEqPoint :: rflPrior
abbrev casesEqContext := publishPoint rflContext casesEqPoint

theorem reachesCasesEq : Admits casesEqPrior casesEqContext := by
  have s : NatProofEqCasesOn.Reads rflContext := by
    constructor <;> readSlot
  exact .point reachesRfl (freshName (by decide)) (NatProofEqCasesOn.step s
    (freshIndex reachesRfl (by decide))
    (fun h => ((by decide : casesEqPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev ndrecEqPoint := NatProofEqNdrec.point 957
abbrev ndrecEqPrior := .point ndrecEqPoint :: casesEqPrior
abbrev ndrecEqContext := publishPoint casesEqContext ndrecEqPoint

theorem reachesNdrecEq : Admits ndrecEqPrior ndrecEqContext := by
  have s : NatProofEqNdrec.Reads casesEqContext := by
    constructor <;> readSlot
  exact .point reachesCasesEq (freshName (by decide)) (NatProofEqNdrec.step s
    (freshIndex reachesCasesEq (by decide))
    (fun h => ((by decide : ndrecEqPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev eqSymmPoint := NatProofEqSymm.point 964
abbrev eqSymmPrior := .point eqSymmPoint :: ndrecEqPrior
abbrev eqSymmContext := publishPoint ndrecEqContext eqSymmPoint

theorem reachesEqSymm : Admits eqSymmPrior eqSymmContext := by
  have s : NatProofEqSymm.Reads ndrecEqContext := by
    constructor <;> readSlot
  exact .point reachesNdrecEq (freshName (by decide)) (NatProofEqSymm.step s
    (freshIndex reachesNdrecEq (by decide))
    (fun h => ((by decide : eqSymmPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev castPoint := NatProofCast.point 968
abbrev castPrior := .point castPoint :: eqSymmPrior
abbrev castContext := publishPoint eqSymmContext castPoint

theorem reachesCast : Admits castPrior castContext := by
  have s : NatProofCast.Reads eqSymmContext := by
    constructor <;> readSlot
  exact .point reachesEqSymm (freshName (by decide)) (NatProofCast.step s
    (freshIndex reachesEqSymm (by decide))
    (fun h => ((by decide : castPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev decEqMatchPoint := NatProofNatDecEqMatch_1.point 949
abbrev decEqMatchPrior := .point decEqMatchPoint :: castPrior
abbrev decEqMatchContext := publishPoint castContext decEqMatchPoint

theorem reachesDecEqMatch : Admits decEqMatchPrior decEqMatchContext := by
  have s : NatProofNatDecEqMatch_1.Reads castContext := by
    constructor <;> readSlot
  exact .point reachesCast (freshName (by decide)) (NatProofNatDecEqMatch_1.step s
    (freshIndex reachesCast (by decide))
    (fun h => ((by decide : decEqMatchPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev boolIdxPoint := NatProofBoolCtorIdx.point 952
abbrev boolIdxPrior := .point boolIdxPoint :: decEqMatchPrior
abbrev boolIdxContext := publishPoint decEqMatchContext boolIdxPoint

theorem reachesBoolIdx : Admits boolIdxPrior boolIdxContext := by
  have nat : NaturalLiteral.NatColumns decEqMatchContext.1 :=
    ⟨rfl,by readSlot,rfl,by readSlot,rfl,by readSlot⟩
  have ns := nat.slots
  have s : NatProofBoolCtorIdx.Reads decEqMatchContext := by
    constructor <;> readSlot
  exact .point reachesDecEqMatch (freshName (by decide)) (NatProofBoolCtorIdx.step s
    (freshIndex reachesDecEqMatch (by decide))
    (fun h => ((by decide : boolIdxPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev boolNcTypePoint := NatProofBoolNoConfusionType.point 951
abbrev boolNcTypePrior := .point boolNcTypePoint :: boolIdxPrior
abbrev boolNcTypeContext := publishPoint boolIdxContext boolNcTypePoint

theorem reachesBoolNcType : Admits boolNcTypePrior boolNcTypeContext := by
  have s : NatProofBoolNoConfusionType.Reads boolIdxContext := by
    constructor <;> readSlot
  exact .point reachesBoolIdx (freshName (by decide)) (NatProofBoolNoConfusionType.step s
    (freshIndex reachesBoolIdx (by decide))
    (fun h => ((by decide : boolNcTypePoint.name ∉ Reserved.protectedNames) h).elim))

abbrev boolNcPoint := NatProofBoolNoConfusion.point 950
abbrev boolNcPrior := .point boolNcPoint :: boolNcTypePrior
abbrev boolNcContext := publishPoint boolNcTypeContext boolNcPoint

theorem reachesBoolNc : Admits boolNcPrior boolNcContext := by
  have b : NatReflectsReduction.BoolColumns boolNcTypeContext := by
    let src := NatDivPrefix.boolColumns
    refine ⟨rfl,rfl,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
    · intro b; cases b <;> rfl
    · intro b; cases b <;> rfl
    · intro b; cases b <;> rfl
    · intro b; cases b <;> decide
    · have := src.data; readSlot
    · intro b; have := src.item b; readSlot
    · intro b; have := src.parent b; readSlot
    · intro b; have := src.fields b; readSlot
    · readSlot
    · readSlot
  have s : NatProofBoolNoConfusion.Reads boolNcTypeContext := by
    constructor <;> readSlot
  exact .point reachesBoolNcType (freshName (by decide)) (NatProofBoolNoConfusion.step s
    (freshIndex reachesBoolNcType (by decide))
    (fun h => ((by decide : boolNcPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev absurdPoint := NatProofAbsurd.point 978
abbrev absurdPrior := .point absurdPoint :: boolNcPrior
abbrev absurdContext := publishPoint boolNcContext absurdPoint

theorem reachesAbsurd : Admits absurdPrior absurdContext := by
  have s : NatProofAbsurd.Reads boolNcContext := by
    constructor <;> readSlot
  exact .point reachesBoolNc (freshName (by decide)) (NatProofAbsurd.step s
    (freshIndex reachesBoolNc (by decide))
    (fun h => ((by decide : absurdPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev brecLePoint := NatProofNatLeBrecOn.point 962
abbrev brecLePrior := .point brecLePoint :: absurdPrior
abbrev brecLeContext := publishPoint absurdContext brecLePoint

theorem reachesBrecLe : Admits brecLePrior brecLeContext := by
  have s : NatProofNatLeBrecOn.Reads absurdContext := by
    constructor <;> readSlot
  exact .point reachesAbsurd (freshName (by decide)) (NatProofNatLeBrecOn.step s
    (freshIndex reachesAbsurd (by decide))
    (fun h => ((by decide : brecLePoint.name ∉ Reserved.protectedNames) h).elim))

abbrev casesBelowPoint := NatProofNatLeBelowCasesOn.point 965
abbrev casesBelowPrior := .point casesBelowPoint :: brecLePrior
abbrev casesBelowContext := publishPoint brecLeContext casesBelowPoint

theorem reachesCasesBelow : Admits casesBelowPrior casesBelowContext := by
  have s : NatProofNatLeBelowCasesOn.Reads brecLeContext := by
    constructor <;> readSlot
  exact .point reachesBrecLe (freshName (by decide)) (NatProofNatLeBelowCasesOn.step s
    (freshIndex reachesBrecLe (by decide))
    (fun h => ((by decide : casesBelowPoint.name ∉ Reserved.protectedNames) h).elim))

end VLean.TermAdmission.NatDivRealCorePrefix
