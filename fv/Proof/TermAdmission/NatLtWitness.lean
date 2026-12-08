/- `Nat.lt` at slot 70: the transparent definition `fun n m => Nat.le (Nat.succ n) m`, checked
generically over the Nat slots and the `Nat.le` former slot. -/
import Proof.TermAdmission.NatLeWitness
import Proof.TermAdmission.PublicSoundnessBridge
import Proof.TermAdmission.PublicAxiomWitnesses

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatLt
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees bindCorrect)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatLeFamily (P leAt constAt fvarChecked sortChecked leChecked succChecked formerType)

/-- What the definition reads from the history. -/
structure Slots (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort L) 0
  succ : G.1.constType 2 0 (.pi N N) 0
  le : G.1.constType 65 0 formerType 0

def ltType : Expr := .pi N (.pi N P)
def ltValue : Expr := .lam N (.lam N (leAt (.app S (.bvar 1)) (.bvar 0)))
def ltName : ConLeche.Name := ConLeche.natName.str "lt"
def ltPoint : Point := ⟨70,ltName,0,ltType,.definition ltValue⟩

variable {G : Context}

theorem formed (s : Slots G) : HasSort G ltType L := by
  have n := constAt (G := G) s.nat rfl rfl rfl
  have inner := piCheck (Γ := G) (A := N) (B := P) n (sortChecked .zero) (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := G) (A := N) (B := .pi N P) n inner (.limax_same _) rfl,.inl rfl⟩

theorem checkedBody (s : Slots G) : Core.Check G.1 G.2 ltValue ltType := by
  have n := constAt (G := G) s.nat rfl rfl rfl
  have c0 := fvarChecked (G := G) 0 N rfl
  have c1 := fvarChecked (G := G) 1 N rfl
  have body := leChecked s.le (succChecked s.succ c0 rfl) c1 rfl rfl
  have inner := lamCheck (Γ := G) (D := N) (b := leAt (.app S (.fvar 0 N)) (.bvar 0)) (T := P) (d := 1) (l := L)
    n body (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,leAt,NatLeFamily.F,S,N,P,Core.Families.Example.Natural.S,Core.Families.Example.Natural.N]) (by decide)
  exact lamCheck (Γ := G) (D := N) (b := .lam N (leAt (.app S (.bvar 1)) (.bvar 0))) (T := .pi N P) (d := 0) (l := L)
    n inner (by decide) ⟨rfl,rfl⟩ (by simp [agrees,Example.bind,leAt,NatLeFamily.F,S,N,P,Core.Families.Example.Natural.S,Core.Families.Example.Natural.N]) (by decide)

theorem step {reserved : Point → Prop} {before : Context} (s : Slots before)
    (fresh : Fresh before 70) (authentic : reserved ltPoint) :
    PointStep reserved before ltPoint (publishPoint before ltPoint) := by
  refine .admit fresh authentic ⟨rfl,rfl,by decide⟩ L (formed s) ?_ (fun _ h => by cases h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,_,checkedBody s,.inl rfl⟩


open NatAddWitness NatLeWitness in
theorem leSlots' : Slots leContext :=
  ⟨.inl NatAddWitnessCases.natSlotsBefore.former,.inl NatAddWitnessCases.natSlotsBefore.succ,leFormerAt⟩

open NatAddWitness NatLeWitness in
theorem ltAuthenticated : Reserved.pointMatches (canonical lePrior) ltPoint = true := by decide

abbrev ltPrior : List Declaration := .point ltPoint :: NatLeWitness.lePrior
abbrev ltContext : Context := publishPoint NatLeWitness.leContext ltPoint

theorem reachesLt : Admits ltPrior ltContext :=
  .point NatLeWitness.reachesLe (NatAddWitness.freshName (by decide))
    (step leSlots' (NatAddWitness.freshIndex NatLeWitness.reachesLe (by decide)) (fun _ => ltAuthenticated))

end VLean.TermAdmission.NatLt
