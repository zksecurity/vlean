import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.BaseEquivalence
import Proof.CoreSoundness.RecursorConversion
import Proof.CoreSoundness.ConversionWitness
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow)
variable {s : Environment} {ds : RecursorRows.Declarations}

theorem fullLegacy {f : Fact} (h : legacy true s f) : Full s ds f :=
  embedLegacy (fun row => baseFull row) h

theorem kUsage {e t : Expr} (h : IotaKReduction s ds e t) : UsesIota s ds .k e t := by
  refine ⟨legacy true s,?_,fun _ x => fullLegacy x⟩
  cases h
  apply IotaStep.red_iota_k <;> first | assumption | exact ⟨_,by assumption,_,_,by assumption,by assumption,_,by assumption,by assumption⟩

theorem etaUsage {e t : Expr} (h : IotaEtaReduction s ds e t) : UsesIota s ds .eta e t := by
  refine ⟨legacy true s,?_,fun _ x => fullLegacy x⟩
  cases h with
  | red_iota_eta eta row pre step fabric stuck pub head fire data cl =>
    refine .red_iota_eta _ _ eta row pre step ?_ stuck pub head fire (.inl data) cl
    cases fabric
    apply StructureRows.EtaExpansion.eta_major <;> assumption

theorem UsesIota.fires {k : IotaKind} {e t : Expr} (h : UsesIota s ds k e t) : Full s ds (.red e t) := by
  obtain ⟨inputs,row,derivations⟩ := h
  exact .step inputs (.iota row) derivations

theorem kFires {e t : Expr} (h : IotaKReduction s ds e t) : Full s ds (.red e t) := (kUsage h).fires
theorem etaFires {e t : Expr} (h : IotaEtaReduction s ds e t) : Full s ds (.red e t) := (etaUsage h).fires

theorem quotientIndFires {e t : Expr} (h : QuotientRows.Reduction s (VLean.CoreSoundness.Red s) (VLean.CoreSoundness.DefEq s) .ind e t) :
    Full s ds (.red e t) :=
  .step (legacy true s) (.ind (QuotientRows.toInduction h)) (fun _ x => fullLegacy x)

theorem projectRoot {a b : Expr} {kind : ProjectionRows.ReductionKind}
    (h : ProjectionReduction s ds.toDeclarations kind a b) : UsesProjection s ds kind a b := by
  refine ⟨legacy true s,?_,fun _ x => fullLegacy x⟩
  cases h
  case red_proj => apply ProjectionRows.Reduction.red_proj <;> assumption
  case red_proj_string => apply ProjectionRows.Reduction.red_proj_string <;> assumption

theorem projectFires {a b : Expr} {kind : ProjectionRows.ReductionKind}
    (h : ProjectionReduction s ds.toDeclarations kind a b) : Full s ds (.red a b) := by
  obtain ⟨inputs,row,der⟩ := projectRoot h
  exact .step inputs (.core (.reduce row)) der

theorem structureRoot {a b : Expr} {mode : Bool} {kind : StructureRows.EqualityKind}
    (h : StructureEquality s ds.toDeclarations kind a b mode) : UsesStructure s ds kind a b mode :=
  ⟨CoreTree s ds.toDeclarations,structureLast h,fun _ x => ofProjectionStructure x⟩

theorem typeRoot {full : Bool} {c i : Nat} {x t : Expr}
    (h : ProjectionTyping s ds.toDeclarations full (.proj c i x) t) : UsesProjectionTyping s ds full c i x t := by
  refine ⟨legacy true s,?_,fun _ x => fullLegacy x⟩
  cases h <;> exact ⟨by assumption,by assumption⟩

theorem projectTypes {full : Bool} {a b : Expr} (h : ProjectionTyping s ds.toDeclarations full a b) :
    Full s ds (if full then .check a b else .infer a b) := by
  cases h
  case check_proj =>
    refine .step (legacy true s) (.core ?_) (fun _ x => fullLegacy x)
    apply Core.Recursive.CoreRow.check_proj <;> assumption
  case infer_proj =>
    refine .step (legacy true s) (.core ?_) (fun _ x => fullLegacy x)
    apply Core.Recursive.CoreRow.infer_proj <;> assumption

theorem liftBase {a b : Expr} (h : LiftReduction s a b) : LiftStep s (Base s) a b := by
  cases h with
  | @red_quot_lift w u v e t re mk ar lv ps fire rep cl =>
    apply LiftStep.red_quot_lift w u v _ _ re mk ar lv
    · simpa only [baseDefEq] using ps
    · simpa only [baseRed] using fire
    · rcases rep with pos | ⟨a,t,get,check,cmp⟩
      · exact .inl pos
      · exact .inr ⟨a,t,get,(strengthenedBase_iff (f := .check _ _)).mpr check,fun ne => ⟨true,(strengthenedBase_iff (f := .defeq _ _ _)).mpr (cmp ne)⟩⟩
    · exact cl

theorem UsesGuard.fires {k : RecursorRows.GuardKind} {e : Expr} {flag : Bool} (h : UsesGuard s ds k e flag) :
    Full s ds (.stuck e flag) := by
  obtain ⟨inputs,row,derivations⟩ := h
  exact .step inputs (.guard ⟨_,row⟩) derivations

-- Only the reduction, inference and stuck buses occur in the three guard rows.
theorem guardFact {b : RecursorRows.Buses} {e : Expr} {flag : Bool}
    (st : b.stuck = VLean.CoreSoundness.Stuck s) (it : b.infer = VLean.CoreSoundness.Infer s) (rd : b.red = VLean.CoreSoundness.Red s)
    (h : RecursorRows.Guard s ds b e flag) : Full s ds (.stuck e flag) := by
  refine .step (legacy true s) (.guard ?_) (fun _ x => fullLegacy x)
  obtain ⟨red,infer,stuck⟩ := b
  dsimp only at st it rd
  subst stuck infer red
  obtain ⟨kind,h⟩ := h
  refine ⟨kind,?_⟩
  cases h
  case stuck_rec => apply RecursorRows.GuardAt.stuck_rec <;> assumption
  case stuck_rec_one => apply RecursorRows.GuardAt.stuck_rec_one <;> assumption
  case stuck_rec_opaque => apply RecursorRows.GuardAt.stuck_rec_opaque <;> assumption

end VLean.Core.Recursive
