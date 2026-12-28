import Proof.K.History.Completed.Routes
import Proof.K.Spans

/-! A NestedStageSlot request names a member of a direct or family
admission. The direct constructor rows read their DirectBlock. A family
constructor reads its FamilyContext, and the family member row reads its
FamilyGroup. The FamilyGroup provider is the seal that requests the span.
For a family member the stage request carries readiness, which the seal
bounds below by the interval start. -/

set_option autoImplicit false
namespace VLean.K.History.Completed
open Swirl

local notation "c" => Swirl.Expr.cur

private def stageFields : List Nat := [0, 2, 3]
private def directFields : List Nat := [2, 8, 7]
private def contextFields : List Nat := [0, 20, 21]
private def groupFields : List Nat := [0, 11, 12]

private def stageProvider (a : Air) (it : Interaction) : Bool :=
  checkSpan a it stageFields ||
    checkHop a it stageFields 52 directFields ||
    checkHop a it stageFields 70 contextFields ||
    checkHop a it stageFields 72 groupFields

private def directProvider (a : Air) (it : Interaction) : Bool :=
  checkSpan a it directFields

private def contextProvider (a : Air) (it : Interaction) : Bool :=
  checkHop a it contextFields 72 groupFields

private def sealSpan : Interaction :=
  ⟨59, [.lit 1, c 19, c 26, c 90], c 4, 1⟩

private def readyDifference : Swirl.Expr := .add (.mul (c 26) (.lit (-1))) (c 74)

private def sealProvider (a : Air) (it : Interaction) : Bool :=
  usesGate a it (c 4) &&
  project (.lit 0) it.message groupFields == [c 19, c 74, c 90] &&
  a.interactions.contains sealSpan &&
  Range.splitMatches a (c 4) (c 26) (c 27) (c 28) &&
  Range.splitMatches a (c 4) readyDifference (c 95) (c 96)

def checkStages (key : OracleCircuit) : Bool :=
  checkBus key 130 stageProvider &&
  checkBus key 52 directProvider &&
  checkBus key 70 contextProvider &&
  checkBus key 72 sealProvider

private theorem le_of_bounded_difference {first ready diff : F}
    (firstBound : first.val < 2 ^ 28) (diffBound : diff.val < 2 ^ 28)
    (eq : first + diff = ready) : first.val ≤ ready.val := by
  have values := congrArg Fin.val eq
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : first.val + diff.val < 2013265921)] at values
  omega

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {block id ready last : F}

private theorem span_of_group (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkBus key 72 sealProvider = true) {message : List F}
    (sent : ((72, message), (1 : F)) ∈ events)
    (fields : project 0 message groupFields = [block, ready, last]) :
    ∃ first : F, ((59, [1, block, first, last]), (1 : F)) ∈ events ∧ first.val ≤ ready.val := by
  obtain ⟨a, r, out, it, m, accepted, included, eq, nonzero, shape⟩ :=
    provider_of_request batch (by decide) checked sent
  simp only [sealProvider, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at shape
  obtain ⟨⟨⟨⟨gate, projection⟩, registered⟩, firstSplit⟩, diffSplit⟩ := shape
  have live := gate_of_match gate accepted (congrArg Prod.snd eq) nonzero
  have payload : it.message.map (total params r) = message := congrArg (fun e : Event => e.1.2) eq
  rw [← payload, project_total, projection] at fields
  simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at fields
  obtain ⟨blockEq, readyEq, lastEq⟩ := fields
  rw [← blockEq, ← readyEq, ← lastEq]
  have span := included _ (L.row_emit accepted registered)
  have firstBound := (Range.split_of_row batch.bounds accepted included firstSplit live).2
  have diffBound := (Range.split_of_row batch.bounds accepted included diffSplit live).2
  have order : (cell r.cur 26).val ≤ (cell r.cur 74).val :=
    le_of_bounded_difference firstBound diffBound (by simp only [readyDifference, total]; grind)
  refine ⟨cell r.cur 26, ?_, order⟩
  simpa only [emit, sealSpan, List.map_cons, List.map_nil, total, live] using span

/-- A unit member-stage request is enclosed by an actual unit staged
AdmissionSpan ending at the member's final rank. The request's lower
endpoint can be the span start or the family readiness rank. -/
theorem span_of_stage_request (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkStages key = true)
    (sent : ((130, [block, id, ready, last]), (1 : F)) ∈ events) :
    ∃ first : F, ((59, [1, block, first, last]), (1 : F)) ∈ events ∧ first.val ≤ ready.val := by
  simp only [checkStages, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨stage, direct⟩, context⟩, group⟩ := checked
  obtain ⟨_, _, _, _, _, accepted, included, eq, nonzero, shape⟩ :=
    provider_of_request batch (by decide) stage sent
  simp only [stageProvider, Bool.or_eq_true] at shape
  rcases shape with ((span | blockHop) | contextHop) | groupHop
  · exact ⟨ready, follow_span span accepted included eq nonzero, le_rfl⟩
  · obtain ⟨message, request, fields⟩ := follow_hop blockHop accepted included eq nonzero
    obtain ⟨_, _, _, _, _, ok, all, matchEq, nz, closing⟩ :=
      provider_of_request batch (by decide) direct request
    have span := follow_span closing ok all matchEq nz
    rw [← fields] at span
    exact ⟨ready, span, le_rfl⟩
  · obtain ⟨message, request, fields⟩ := follow_hop contextHop accepted included eq nonzero
    obtain ⟨_, _, _, _, _, ok, all, matchEq, nz, next⟩ :=
      provider_of_request batch (by decide) context request
    obtain ⟨groupMessage, groupRequest, groupLink⟩ := follow_hop next ok all matchEq nz
    exact span_of_group batch group groupRequest (groupLink.symm.trans fields.symm)
  · obtain ⟨message, request, fields⟩ := follow_hop groupHop accepted included eq nonzero
    exact span_of_group batch group request fields.symm

end VLean.K.History.Completed
