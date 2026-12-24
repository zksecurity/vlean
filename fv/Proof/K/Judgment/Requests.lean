import Proof.K.Judgment.Meaning
import Proof.K.Expressions.Rows

/-! Local judgment requests, with bounds taken from the matched row even
when the sending row only checks a difference of ranks. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core Core.Families JudgmentRouting

/-- All four judgments use the same event list and expression store. -/
structure Routing (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) : Prop where
  range : Range.LookupBounds events
  ranks : Ranks.checkProviderInventory key = true
  provider : ∀ {bus msg}, IsJudgmentBus bus → ((bus, msg), (1 : F)) ∈ events →
    HasProvider key params pvs traces events bus msg

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event} {d : Point.Reading}
  {Γ : Context}

theorem Routing.of_batch {heights : List (Option Nat)}
    (batch : Expressions.Batch key params pvs heights traces events)
    (inventory : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true) :
    Routing key params pvs traces events := by
  obtain ⟨_, balance, external⟩ := batch.balance
  exact ⟨batch.bounds, ranks, fun bus sent => provider_of_request
    (Generated.decodeCheckedKernel_iff.mp batch.decoded).1 inventory batch.evaluation
    balance external bus sent⟩

theorem Routing.ranked {bus : Nat} {pre : List F} {k : F}
    (routing : Routing key params pvs traces events)
    (onBus : IsJudgmentBus bus)
    (sent : ((bus, pre ++ [k]), (1 : F)) ∈ events) :
    k.val < 2 ^ 28 ∧ HasProvider key params pvs traces events bus (pre ++ [k]) := by
  have provider := routing.provider onBus sent
  refine ⟨Ranks.MatchedProvider.rank_lt routing.ranks ?_ routing.range provider.matched, provider⟩
  rcases onBus with rfl | rfl | rfl | rfl <;> decide

/-- The judgment request in any of the four export rows is one of
the conclusions of the simultaneous induction. -/
theorem Requested.holds {kind : Nat} {x y rank : F}
    (sent : Requested events kind x y rank) (listed : kind ∈ [1,2,3,4])
    (routing : Routing key params pvs traces events)
    (rows : Point.Below key params pvs traces events d Γ (2 ^ 28)) :
    Holds Γ kind (d.expr x) (d.expr y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · obtain ⟨lt, p⟩ := routing.ranked (bus := 18) (pre := [x,y]) (k := rank) (by decide) sent
    exact rows.check lt p
  · obtain ⟨lt, p⟩ := routing.ranked (bus := 19) (pre := [x,y]) (k := rank) (by decide) sent
    exact rows.infer lt p
  · obtain ⟨lt, p⟩ := routing.ranked (bus := 20) (pre := [x,y]) (k := rank) (by decide) sent
    exact rows.red lt p
  · obtain ⟨lt, p⟩ := routing.ranked (bus := 21) (pre := [x,y,1]) (k := rank) (by decide) sent
    exact rows.defeq (mode := true) lt p

theorem Exported.of_rows {e : Entry} {log : J0.Log} {read : J0.Digest → VLean.Expr}
    (exp : Exported log events e) (good : ¬J0.Bad log)
    (operands : ReadsOperands d read events)
    (routing : Routing key params pvs traces events)
    (rows : Point.Below key params pvs traces events d Γ (2 ^ 28)) :
    Meaning Γ read log e :=
  exp.meaning good operands fun listed sent => sent.holds listed routing rows

end VLean.K.Judgment
