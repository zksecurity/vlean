import Proof.K.ExportCore.Execution
import Batteries.Tactic.OpenPrivate

/-! The judgment boundary uses the precomputed FACT header for its
kind, then ADDR_FACT. Both belong to the same setup replay as CORE. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl J0 ExportCore

def factHeader (kind : Nat) : Digest := 90 :: ofNat kind :: List.replicate 6 0

def factSeed (kind : Nat) := 16 * (26 + kind)

structure Seed (params : Array F) (log : Log) (slot : Nat) (head : Digest) : Prop where
  start : (⟨zero, head, paramDigest params slot⟩ : Call) ∈ log
  negative : ∀ i < 8, cell params (slot + 1 + 2 * i) = -cell params (slot + 2 * i)

structure Setup (params : Array F) (log : Log) : Prop where
  core : ExportCore.SetupLogged params log
  info : Hash log 73 [] (paramDigest params 304)
  address : Seed params log 256 (header 57)
  fact : ∀ k ∈ [1, 2, 3, 4], Seed params log (factSeed k) (factHeader k)

private def AtHeader (i : Nat) (h : EndToEnd.Digest) : Prop :=
  SetupData.literals[i + 1]? = some h ∧ SetupData.steps[i]? = some (0, i + 1) ∧
  SetupData.roots[i]? = some (459 + i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem layout :
    SetupData.literals.size = 459 ∧ SetupData.literals[0]? = some EndToEnd.zero ∧
    AtHeader 16 #v[57,0,0,0,0,0,0,0] ∧
    AtHeader 19 #v[73,0,0,0,0,0,0,0] ∧
    ∀ k ∈ [1, 2, 3, 4], AtHeader (26 + k) #v[90,ofNat k,0,0,0,0,0,0] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  case' refine_3 =>
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨rfl, ?_, rfl⟩
    rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]
    rfl

attribute [local irreducible] SetupData.steps SetupData.roots SetupData.literals

private theorem seed_of_replay {params : Array F} {arena : Nat → Vector F 8} {log : Log}
    (replay : SetupReplay arena params log) {i : Nat} {h : EndToEnd.Digest}
    (atHeader : AtHeader i h) : Seed params log (16 * i) h.toList := by
  obtain ⟨lit, row, root⟩ := atHeader
  constructor
  · have call := replay.step _ _ _ row
    rw [layout.1, replay.literal _ _ layout.2.1, replay.literal _ _ lit] at call
    rw [root_digest replay root]
    exact call
  · intro j hj
    obtain ⟨pos, neg⟩ := replay.root i _ root ⟨j, hj⟩
    change params[16 * i + 2 * j]? = _ at pos
    change params[16 * i + (2 * j + 1)]? = _ at neg
    rw [show 16 * i + 1 + 2 * j = 16 * i + (2 * j + 1) by omega]
    simp only [cell, pos, neg, Option.getD_some]

theorem Setup.of_replay {params : Array F} {arena : Nat → Vector F 8} {log : Log}
    (replay : SetupReplay arena params log) : Setup params log :=
  ⟨ExportCore.SetupLogged.of_replay layout_checked replay,
    .step (seed_of_replay replay layout.2.2.2.1).start .done,
    seed_of_replay replay layout.2.2.1,
    fun k hk => seed_of_replay replay (layout.2.2.2.2 k hk)⟩

end VLean.K.Judgment
