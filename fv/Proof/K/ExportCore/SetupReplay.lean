import Proof.K.ExportCore.Setup
import Proof.K.SetupData

/-! Recover the CORE setup premises from a logged replay of the generated
setup DAG and the associated signed parameter slots. -/

set_option autoImplicit false
namespace VLean.K.ExportCore
open Swirl J0

/-- Facts an adapter can supply about the setup arena, independently of any
local K row. Every edge records a forward application compression. -/
structure SetupReplay (arena : Nat → Vector F 8) (params : Array F) (log : Log) : Prop where
  literal : ∀ i value, SetupData.literals[i]? = some value → arena i = value
  step : ∀ i left right, SetupData.steps[i]? = some (left, right) →
    (⟨(arena left).toList, (arena right).toList,
      (arena (SetupData.literals.size + i)).toList⟩ : Call) ∈ log
  root : ∀ i node, SetupData.roots[i]? = some node → ∀ limb : Fin 8,
    params[16 * i + 2 * limb.val]? = some (arena node)[limb.val] ∧
    params[16 * i + (2 * limb.val + 1)]? = some (-(arena node)[limb.val])

private theorem root_digest {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) {i node : Nat}
    (root : SetupData.roots[i]? = some node) :
    paramDigest params (16 * i) = (arena node).toList := by
  apply List.ext_getElem (by simp [paramDigest])
  intro limb hi _
  have bound : limb < 8 := by simpa [paramDigest] using hi
  simp [paramDigest, cell, (replay.root i node root ⟨limb, bound⟩).1]

private theorem quotient_calls {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) (slot address info addressed informed core : Nat)
    (size : SetupData.literals.size = 459)
    (headerRoot : SetupData.roots[24]? = some 483)
    (emptyRoot : SetupData.roots[22]? = some 481)
    (addressRoot : SetupData.roots[slot - 2]? = some address)
    (infoRoot : SetupData.roots[slot - 1]? = some info)
    (coreRoot : SetupData.roots[slot]? = some core)
    (addressEdge : SetupData.steps[addressed - 459]? = some (483, address))
    (infoEdge : SetupData.steps[informed - 459]? = some (addressed, info))
    (coreEdge : SetupData.steps[core - 459]? = some (informed, 481))
    (hAddressed : 459 ≤ addressed) (hInformed : 459 ≤ informed) (hCore : 459 ≤ core)
    (hSlot : 2 ≤ slot) :
    ∃ a b : Digest,
      (⟨paramDigest params 384, paramDigest params (16 * slot - 32), a⟩ : Call) ∈ log ∧
      (⟨a, paramDigest params (16 * slot - 16), b⟩ : Call) ∈ log ∧
      (⟨b, paramDigest params 352, paramDigest params (16 * slot)⟩ : Call) ∈ log := by
  have hHeader := root_digest replay headerRoot
  have hEmpty := root_digest replay emptyRoot
  have c0 := replay.step _ _ _ addressEdge
  have c1 := replay.step _ _ _ infoEdge
  have c2 := replay.step _ _ _ coreEdge
  rw [size, show 459 + (addressed - 459) = addressed by omega] at c0
  rw [size, show 459 + (informed - 459) = informed by omega] at c1
  rw [size, show 459 + (core - 459) = core by omega] at c2
  refine ⟨(arena addressed).toList, (arena informed).toList, ?_, ?_, ?_⟩
  · rw [show 16 * slot - 32 = 16 * (slot - 2) by omega, hHeader,
      root_digest replay addressRoot]
    exact c0
  · rw [show 16 * slot - 16 = 16 * (slot - 1) by omega, root_digest replay infoRoot]
    exact c1
  · rw [hEmpty, root_digest replay coreRoot]
    exact c2

private def checkQuotient (slot address info addressed informed core : Nat) : Bool :=
  decide (SetupData.roots[slot - 2]? = some address) &&
  decide (SetupData.roots[slot - 1]? = some info) &&
  decide (SetupData.roots[slot]? = some core) &&
  decide (SetupData.steps[addressed - 459]? = some (483, address)) &&
  decide (SetupData.steps[informed - 459]? = some (addressed, info)) &&
  decide (SetupData.steps[core - 459]? = some (informed, 481))

/-- Audit the relevant edges and root slots directly against the generated
setup data. The executable fixture checks this guard with the production DAG. -/
def checkSetupLayout : Bool :=
  decide (SetupData.literals.size = 459) &&
  decide (SetupData.literals[0]? = some (#v[0, 0, 0, 0, 0, 0, 0, 0] : Vector F 8)) &&
  decide (SetupData.literals[25]? = some (#v[81, 0, 0, 0, 0, 0, 0, 0] : Vector F 8)) &&
  decide (SetupData.steps[24]? = some (0, 25)) &&
  decide (SetupData.roots[24]? = some 483) &&
  decide (SetupData.roots[22]? = some 481) &&
  checkQuotient 109 8721 9659 9660 9661 9662 &&
  checkQuotient 114 8724 9669 9670 9671 9672 &&
  checkQuotient 119 8728 9695 9696 9697 9698 &&
  checkQuotient 124 8732 9722 9723 9724 9725

-- Reduce the individual edges through the chunk list, avoiding the
-- allocation of one fully flattened replay array in the kernel.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem layout_checked : checkSetupLayout = true := by
  simp only [checkSetupLayout, checkQuotient, Bool.and_eq_true, decide_eq_true_eq]
  repeat' apply And.intro
  all_goals try rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]
  all_goals rfl

/-- A logged replay of the frozen setup DAG includes the header call and all
twelve compression calls that implement the four precomputed quotient cores. -/
theorem SetupLogged.of_replay {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (checked : checkSetupLayout = true)
    (replay : SetupReplay arena params log) : SetupLogged params log := by
  simp only [checkSetupLayout, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨size, zeroLit⟩, headerLit⟩, headerStep⟩, seed⟩, empty⟩, q0⟩, q1⟩, q2⟩, q3⟩ :=
    checked
  have quotient (slot address info addressed informed core : Nat)
      (check : checkQuotient slot address info addressed informed core = true)
      (haddr : 459 ≤ addressed) (hinfo : 459 ≤ informed) (hc : 459 ≤ core)
      (hs : 2 ≤ slot) :
      ∃ a b : Digest,
        (⟨paramDigest params 384, paramDigest params (16 * slot - 32), a⟩ : Call) ∈ log ∧
        (⟨a, paramDigest params (16 * slot - 16), b⟩ : Call) ∈ log ∧
        (⟨b, paramDigest params 352, paramDigest params (16 * slot)⟩ : Call) ∈ log := by
    simp only [checkQuotient, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨⟨ar, ir⟩, cr⟩, ae⟩, ie⟩, ce⟩ := check
    exact quotient_calls replay slot address info addressed informed core size seed empty
      ar ir cr ae ie ce haddr hinfo hc hs
  refine ⟨?_, ?_, ?_⟩
  · have c := replay.step 24 0 25 headerStep
    rw [size, replay.literal _ _ zeroLit, replay.literal _ _ headerLit] at c
    rw [root_digest replay seed]
    exact c
  · intro i hi
    have slots := replay.root 24 483 seed ⟨i, hi⟩
    have pos : 384 + 2 * i = 16 * 24 + 2 * i := by omega
    have neg : 385 + 2 * i = 16 * 24 + (2 * i + 1) := by omega
    rw [pos, neg]
    simp only [cell, slots.1, slots.2, Option.getD_some]
  · intro slot hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact quotient 109 8721 9659 9660 9661 9662 q0 (by decide) (by decide) (by decide) (by decide)
    · exact quotient 114 8724 9669 9670 9671 9672 q1 (by decide) (by decide) (by decide) (by decide)
    · exact quotient 119 8728 9695 9696 9697 9698 q2 (by decide) (by decide) (by decide) (by decide)
    · exact quotient 124 8732 9722 9723 9724 9725 q3 (by decide) (by decide) (by decide) (by decide)

end VLean.K.ExportCore
