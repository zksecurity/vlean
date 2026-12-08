/- The exported Nat.div declaration and its proof closure, admitted from
   the empty context. Only already-proved type and reduction rows are replayed. -/
import Proof.TermAdmission.NatDivisionRealSubProofs
import Proof.TermAdmission.NatDivisionAndCasesOnReal
import Proof.TermAdmission.NatDivisionRealLeTransitive
import Proof.TermAdmission.NatDivisionRealSubtraction
import Proof.TermAdmission.NatDivisionRealEntryPoints
import Proof.TermAdmission.NatDivisionFuelReal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatDivisionRealHistory
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatDivRealComparisonPrefix (decLeProofPrior decLeProofContext reachesDecLeProof decLeProofReads)
open NatDivRealReadSupport (Reads)
open NatDivisionRealSubProofs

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


abbrev divRecMatchPoint := NatProof_privateInitPrelude0NatDiv_rec_lemmaMatch_1_1.point 999
abbrev divRecMatchPrior := .point divRecMatchPoint :: subLtPrior
abbrev divRecMatchContext := publishPoint subLtContext divRecMatchPoint

theorem reachesDivRecMatch : Admits divRecMatchPrior divRecMatchContext := by
  have s : NatProof_privateInitPrelude0NatDiv_rec_lemmaMatch_1_1.Reads subLtContext := by replayReads subLtReads
  exact .point reachesSubLt (freshName (by decide)) (NatProof_privateInitPrelude0NatDiv_rec_lemmaMatch_1_1.step s
    (freshIndex reachesSubLt (by decide))
    (fun h => ((by decide : divRecMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem divRecMatchReads : Reads divRecMatchContext :=
  subLtReads.point divRecMatchPoint (by decide)

abbrev divRecPoint := NatProofNatDiv_rec_lemma.point 979
abbrev divRecPrior := .point divRecPoint :: divRecMatchPrior
abbrev divRecContext := publishPoint divRecMatchContext divRecPoint

theorem reachesDivRec : Admits divRecPrior divRecContext := by
  have s : NatProofNatDiv_rec_lemma.Reads divRecMatchContext := by replayReads divRecMatchReads
  exact .point reachesDivRecMatch (freshName (by decide)) (NatProofNatDiv_rec_lemma.step s
    (freshIndex reachesDivRecMatch (by decide))
    (fun h => ((by decide : divRecPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem divRecReads : Reads divRecContext :=
  divRecMatchReads.point divRecPoint (by decide)

abbrev divFuelPoint := NatProofNatDivRecFuelLemma.point 189
abbrev divFuelPrior := .point divFuelPoint :: divRecPrior
abbrev divFuelContext := publishPoint divRecContext divFuelPoint

theorem reachesDivFuel : Admits divFuelPrior divFuelContext := by
  have s : NatProofNatDivRecFuelLemma.Reads divRecContext := by replayReads divRecReads
  exact .point reachesDivRec (freshName (by decide)) (NatProofNatDivRecFuelLemma.step s
    (freshIndex reachesDivRec (by decide))
    (fun h => ((by decide : divFuelPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem divFuelReads : Reads divFuelContext :=
  divRecReads.point divFuelPoint (by decide)

abbrev divMatchPoint := NatSourceNatdivgomatch_1.point 184
abbrev divMatchPrior := .point divMatchPoint :: divFuelPrior
abbrev divMatchContext := publishPoint divFuelContext divMatchPoint

theorem reachesDivMatch : Admits divMatchPrior divMatchContext := by
  have s : NatSourceNatdivgomatch_1.Reads divFuelContext := by replayReads divFuelReads
  exact .point reachesDivFuel (freshName (by decide)) (NatSourceNatdivgomatch_1.step s
    (freshIndex reachesDivFuel (by decide))
    (fun h => ((by decide : divMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem divMatchReads : Reads divMatchContext :=
  divFuelReads.point divMatchPoint (by decide)

abbrev divWorkerPoint := NatSourceNatdivgo_f.point 185
abbrev divWorkerPrior := .point divWorkerPoint :: divMatchPrior
abbrev divWorkerContext := publishPoint divMatchContext divWorkerPoint

theorem reachesDivWorker : Admits divWorkerPrior divWorkerContext := by
  have s : NatSourceNatdivgo_f.Reads divMatchContext := by replayReads divMatchReads
  exact .point reachesDivMatch (freshName (by decide)) (NatSourceNatdivgo_f.step s
    (freshIndex reachesDivMatch (by decide))
    (fun h => ((by decide : divWorkerPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem divWorkerReads : Reads divWorkerContext :=
  divMatchReads.point divWorkerPoint (by decide)

abbrev divGoPoint := NatSourceNatdivgo.point 186
abbrev divGoPrior := .point divGoPoint :: divWorkerPrior
abbrev divGoContext := publishPoint divWorkerContext divGoPoint

theorem reachesDivGo : Admits divGoPrior divGoContext := by
  have s : NatSourceNatdivgo.Reads divWorkerContext := by replayReads divWorkerReads
  exact .point reachesDivWorker (freshName (by decide)) (NatSourceNatdivgo.step s
    (freshIndex reachesDivWorker (by decide))
    (fun h => ((by decide : divGoPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem divGoReads : Reads divGoContext :=
  divWorkerReads.point divGoPoint (by decide)

abbrev divPoint := NatSourceNatdiv.point 187
abbrev divPrior := .point divPoint :: divGoPrior
abbrev divContext := publishPoint divGoContext divPoint

theorem reachesDiv : Admits divPrior divContext := by
  have s : NatSourceNatdiv.Reads divGoContext := by replayReads divGoReads
  exact .point reachesDivGo (freshName (by decide)) (NatSourceNatdiv.step s
    (freshIndex reachesDivGo (by decide))
    (fun _ => by decide))

theorem divReads : Reads divContext :=
  divGoReads.point divPoint (by decide)

end VLean.TermAdmission.NatDivisionRealHistory
