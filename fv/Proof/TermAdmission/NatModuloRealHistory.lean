/- Admit the exported modulus definitions over the axiom-free division history. -/
import Proof.TermAdmission.NatDivisionRealHistory
import Proof.TermAdmission.NatModuloRealPoints

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatModuloRealHistory
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatDivisionRealHistory (divPrior divContext reachesDiv divReads)
open NatDivRealReadSupport (Reads)

local macro "readSlot" : tactic => `(tactic|
  repeat' first
  | assumption | rfl
  | exact .inr ⟨rfl,rfl,rfl⟩
  | exact .inr ⟨rfl,rfl⟩
  | exact .inr ⟨_,.head _,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  | apply Or.inl
  | (first | (intro h; cases h; done))
  | decide)

local macro "replayReads" old:term : tactic => `(tactic| (
  let s := $old
  have := s.literals
  have := s.literals.slots
  have := s.recf
  have := s.recf.recData
  have := s.zerof
  have := s.fam.indData
  have := s.pprod
  have := s.proj
  have := s.bool
  have := s.ofnat
  have := s.le
  have := s.lt
  have := s.add
  have := s.hadd
  have := s.sub
  have := s.hsub
  constructor <;> readSlot))


abbrev modWorkerPoint := NatSourceNatmodCorego_f.point 134
abbrev modWorkerPrior := .point modWorkerPoint :: divPrior
abbrev modWorkerContext := publishPoint divContext modWorkerPoint

theorem reachesModWorker : Admits modWorkerPrior modWorkerContext := by
  have s : NatSourceNatmodCorego_f.Reads divContext := by replayReads divReads
  exact .point reachesDiv (freshName (by decide)) (NatSourceNatmodCorego_f.step s
    (freshIndex reachesDiv (by decide))
    (fun h => ((by decide : modWorkerPoint.name ∉ Reserved.protectedNames) h).elim))

theorem modWorkerReads : Reads modWorkerContext :=
  divReads.point modWorkerPoint (by decide)

abbrev modGoPoint := NatSourceNatmodCorego.point 135
abbrev modGoPrior := .point modGoPoint :: modWorkerPrior
abbrev modGoContext := publishPoint modWorkerContext modGoPoint

theorem reachesModGo : Admits modGoPrior modGoContext := by
  have s : NatSourceNatmodCorego.Reads modWorkerContext := by replayReads modWorkerReads
  exact .point reachesModWorker (freshName (by decide)) (NatSourceNatmodCorego.step s
    (freshIndex reachesModWorker (by decide))
    (fun h => ((by decide : modGoPoint.name ∉ Reserved.protectedNames) h).elim))

theorem modGoReads : Reads modGoContext :=
  modWorkerReads.point modGoPoint (by decide)

abbrev modCorePoint := NatSourceNatmodCore.point 136
abbrev modCorePrior := .point modCorePoint :: modGoPrior
abbrev modCoreContext := publishPoint modGoContext modCorePoint

theorem reachesModCore : Admits modCorePrior modCoreContext := by
  have s : NatSourceNatmodCore.Reads modGoContext := by replayReads modGoReads
  exact .point reachesModGo (freshName (by decide)) (NatSourceNatmodCore.step s
    (freshIndex reachesModGo (by decide))
    (fun h => ((by decide : modCorePoint.name ∉ Reserved.protectedNames) h).elim))

theorem modCoreReads : Reads modCoreContext :=
  modGoReads.point modCorePoint (by decide)

abbrev itePoint := NatSourceite.point 132
abbrev itePrior := .point itePoint :: modCorePrior
abbrev iteContext := publishPoint modCoreContext itePoint

theorem reachesIte : Admits itePrior iteContext := by
  have s : NatSourceite.Reads modCoreContext := by replayReads modCoreReads
  exact .point reachesModCore (freshName (by decide)) (NatSourceite.step s
    (freshIndex reachesModCore (by decide))
    (fun h => ((by decide : itePoint.name ∉ Reserved.protectedNames) h).elim))

theorem iteReads : Reads iteContext :=
  modCoreReads.point itePoint (by decide)

abbrev namedPoint := NatSourcenamedPattern.point 133
abbrev namedPrior := .point namedPoint :: itePrior
abbrev namedContext := publishPoint iteContext namedPoint

theorem reachesNamed : Admits namedPrior namedContext := by
  have s : NatSourcenamedPattern.Reads iteContext := by replayReads iteReads
  exact .point reachesIte (freshName (by decide)) (NatSourcenamedPattern.step s
    (freshIndex reachesIte (by decide))
    (fun h => ((by decide : namedPoint.name ∉ Reserved.protectedNames) h).elim))

theorem namedReads : Reads namedContext :=
  iteReads.point namedPoint (by decide)

abbrev modMatchPoint := NatSourceNatmodmatch_1.point 137
abbrev modMatchPrior := .point modMatchPoint :: namedPrior
abbrev modMatchContext := publishPoint namedContext modMatchPoint

theorem reachesModMatch : Admits modMatchPrior modMatchContext := by
  have s : NatSourceNatmodmatch_1.Reads namedContext := by replayReads namedReads
  exact .point reachesNamed (freshName (by decide)) (NatSourceNatmodmatch_1.step s
    (freshIndex reachesNamed (by decide))
    (fun h => ((by decide : modMatchPoint.name ∉ Reserved.protectedNames) h).elim))

theorem modMatchReads : Reads modMatchContext :=
  namedReads.point modMatchPoint (by decide)

abbrev modPoint := NatSourceNatmod.point 138
abbrev modPrior := .point modPoint :: modMatchPrior
abbrev modContext := publishPoint modMatchContext modPoint

theorem reachesMod : Admits modPrior modContext := by
  have s : NatSourceNatmod.Reads modMatchContext := by replayReads modMatchReads
  exact .point reachesModMatch (freshName (by decide)) (NatSourceNatmod.step s
    (freshIndex reachesModMatch (by decide))
    (fun _ => by decide))

theorem modReads : Reads modContext :=
  modMatchReads.point modPoint (by decide)

end VLean.TermAdmission.NatModuloRealHistory
