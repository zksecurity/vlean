import Proof.K.History.Stage.Context
import Proof.K.History.Before
import Proof.K.History.Nested
import Proof.K.Family.DataRank
import Proof.K.Family.RecData
import Proof.K.Judgment.AtCut

/-! The declaration at a ranked lookup is complete at the rank of the
lookup. This is stronger than type availability, which may be provisional.
Consequently the earlier history supplies the owner and rule lookups too. -/
set_option autoImplicit false
namespace VLean.K.History.Batch

open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open Judgment (EarlierCtor EarlierRec)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {arity : Nat → Nat} {last : F}
  (b : Batch key params log)

local notation "d" => (b.localReader ids)
local notation "Δ" => (Stage.base Γ ids params log arity)

theorem ranked_at_finish (layout : Layout key) (setup : Setup params log)
    (arities : Slot.checkImportArities key = true)
    (recursors : Family.RecData.checkInventory key = true)
    (members : Family.DataRank.checkInventory key = true)
    (ok : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (points : b.Earlier ids ds last.val) (past : b.Members ids ds last.val)
    (pending : b.Pending ids Γ arity) :
    Judgment.Stuck.RankedDeclarations Δ d b.events last.val ∧
    Judgment.Iota.RankedRules Δ d b.w.traces b.events last.val := by
  have reads := b.reads_before ids layout setup ok pending
  have decls := b.declarations ids layout reads
  have rules := b.recursors ids layout setup ok imports reads
  have typedCtor : ∀ {i}, EarlierCtor b.events last.val i → HasType Γ ((b.localReader ids).slot i) := by
    rintro i ⟨_, _, _, req, lt⟩
    exact b.ctorData_typed layout setup arities members ok imports points past req lt
  have typedRec : ∀ {i}, EarlierRec b.events last.val i → HasType Γ ((b.localReader ids).slot i) := by
    rintro i ⟨_, _, _, req, lt⟩
    exact b.recData_typed layout setup arities recursors ok imports points past req lt
  have ranked := decls.atCut (limit := last.val) b.evaluated layout.judgments.projection
  constructor
  · refine ⟨decls.kind, decls.pointHead, decls.theoremHead, fun slot _ => reads.inductiveSlot slot,
      decls.publicSlot, ?_, ?_, ?_, ?_, ?_, decls.succ⟩
    · intro i pre ni q req
      exact ⟨(ranked.recData req).1, fun lt =>
        decls.recData req (typedRec ⟨_, _, _, req, lt⟩)⟩
    · intro i np ni nc flag q req
      exact ⟨(ranked.indData req).1, fun lt =>
        decls.indData req (b.indData_typed layout setup arities members ok imports points past req lt)⟩
    · exact fun req early => decls.ctorOf req (.inl (typedCtor early))
    · intro i np nf q req
      exact ⟨(ranked.ctorData req).1, fun lt =>
        decls.ctorData req (typedCtor ⟨_, _, _, req, lt⟩)⟩
    · intro i np q req
      exact ⟨(ranked.recK req).1, fun lt =>
        decls.recK req (b.recK_typed layout setup arities recursors ok imports points past req lt)⟩
  · refine ⟨rules.constructorSlot, rules.universeCount, rules.successor, rules.publicExpr,
      fun req early => rules.ctorOf req (.inl (typedCtor early)), ?_⟩
    intro i j count ctor rhs address hash first second digest a c e f g h k l m n o early
    exact rules.recItem a c e f g h k l m n o (typedRec early)

end VLean.K.History.Batch
