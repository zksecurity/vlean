import Proof.K.Judgment.Iota.Ranked
import Proof.K.Judgment.Projection

/-! A reader valid at all declaration ranks works at every cut. The
provider inventories supply the bounds, including for unused slots. -/
set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core Core.Families Expressions

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {limit : Nat}

theorem declaration_rank {bus : Nat} {pre : List F} {rank : F}
    (batch : Batch key params pvs heights traces events)
    (inv : Projection.checkInventory key = true)
    (mem : bus ∈ Projection.rankedBuses) (sent : ((bus, pre ++ [rank]), (1 : F)) ∈ events) :
    rank.val < 2 ^ 28 := by
  simp only [Projection.checkInventory, Bool.and_eq_true] at inv
  have ne : bus ≠ 2 := by rintro rfl; exact absurd mem (by decide)
  exact (Projection.ranked_request batch (Projection.ranked inv.1.1.1.1 mem) ne sent).1

theorem Stuck.ReadsDeclarations.atCut (reads : Stuck.ReadsDeclarations Γ d events)
    (batch : Batch key params pvs heights traces events) (inv : Projection.checkInventory key = true) :
    Stuck.RankedDeclarations Γ d events limit where
  kind := reads.kind
  pointHead := reads.pointHead
  theoremHead := reads.theoremHead
  inductiveSlot := reads.inductiveSlot
  publicSlot := reads.publicSlot
  recData {i pre ni rank} sent :=
    ⟨declaration_rank (bus := 81) (pre := [i, pre, ni]) batch inv (by decide) sent, fun _ => reads.recData sent⟩
  indData {i np ni nc flag rank} sent :=
    ⟨declaration_rank (bus := 84) (pre := [i, np, ni, nc, flag]) batch inv (by decide) sent,
      fun _ => reads.indData sent⟩
  ctorOf sent _ := reads.ctorOf sent
  ctorData {i np nf rank} sent :=
    ⟨declaration_rank (bus := 85) (pre := [i, np, nf]) batch inv (by decide) sent, fun _ => reads.ctorData sent⟩
  recK {i np rank} sent :=
    ⟨declaration_rank (bus := 83) (pre := [i, np]) batch inv (by decide) sent, fun _ => reads.recK sent⟩
  succ := reads.succ

theorem Iota.ReadsRules.atCut (reads : Iota.ReadsRules Γ d traces events) :
    Iota.RankedRules Γ d traces events limit where
  constructorSlot := reads.constructorSlot
  universeCount := reads.universeCount
  successor := reads.successor
  publicExpr := reads.publicExpr
  ctorOf sent _ := reads.ctorOf sent
  recItem a b c e f g j k x y z _ := reads.recItem a b c e f g j k x y z

end VLean.K.Judgment
