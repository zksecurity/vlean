import Proof.K.Nested.View.Annotations
import Proof.K.Nested.View.BlockType
import Proof.K.ExportCore.SetupReplay

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl J0

variable {arena : Nat → Vector F 8} {params : Array F} {log : Log}

theorem negativeParam_of_replay (replay : ExportCore.SetupReplay arena params log)
    {i node limb : Nat} (root : SetupData.roots[i]? = some node) (small : limb < 8) :
    cell params (16*i+1+2*limb) = -cell params (16*i+2*limb) := by
  have values := replay.root i node root ⟨limb, small⟩
  rw [show 16*i+1+2*limb = 16*i+(2*limb+1) by omega]
  simp only [cell, values.1, values.2, Option.getD_some]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem blockInterfaceSeed_of_replay (replay : ExportCore.SetupReplay arena params log) :
    (⟨zero, header 58, ExportCore.paramDigest params 272⟩ : Call) ∈ log := by
  have edge : SetupData.steps[17]? = some (0, 18) := by
    rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]
    rfl
  have call := replay.step _ _ _ edge
  have z : SetupData.literals[0]? = some (#v[0, 0, 0, 0, 0, 0, 0, 0] : Vector F 8) := rfl
  have tagged : SetupData.literals[18]? = some (#v[58, 0, 0, 0, 0, 0, 0, 0] : Vector F 8) := rfl
  rw [replay.literal _ _ z, replay.literal _ _ tagged] at call
  rw [show (272 : Nat) = 16*17 by decide, ExportCore.root_digest replay
    (show SetupData.roots[17]? = some 477 from rfl)]
  exact call

set_option maxRecDepth 20000 in
theorem blockType_of_replay {key : OracleCircuit} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {d : Expressions.Decoders} {tables : Digest → Core.Families.Nested.SourceGroup}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (replay : ExportCore.SetupReplay arena params log) (logged : UnitCompressLogged log events)
    (groups : SourceGroupReads log events d tables) :
    BlockMembers events d tables :=
  blockType_of_request batch checked logged (blockInterfaceSeed_of_replay replay)
    (fun _ small => negativeParam_of_replay replay
      (show SetupData.roots[17]? = some 477 from rfl) small) groups

set_option maxRecDepth 20000 in
theorem annotationNegatives_of_replay (replay : ExportCore.SetupReplay arena params log) :
    ∀ start ∈ [1552,1584,1616,1648], ∀ j < 8,
      cell params (start+1+2*j) = -cell params (start+2*j) := by
  intro start listed j small
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact negativeParam_of_replay replay (show SetupData.roots[97]? = some 8774 from rfl) small
  · exact negativeParam_of_replay replay (show SetupData.roots[99]? = some 9650 from rfl) small
  · exact negativeParam_of_replay replay (show SetupData.roots[101]? = some 1266 from rfl) small
  · exact negativeParam_of_replay replay (show SetupData.roots[103]? = some 9656 from rfl) small

end VLean.K.Nested.View
