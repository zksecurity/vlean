import Proof.K.ExportCore
import Proof.K.ExportCore.Execution
import Proof.EndToEnd.EncodingSchedule
import Batteries.Tactic.OpenPrivate

/-! Judgment exports and precomputed quotient exports cannot supply the
interface of an opened theorem. This uses the actual setup slots and only
binding of chains started at zero. -/

set_option autoImplicit false
namespace VLean.K.ExportCore
open Swirl J0
open EndToEnd.Encoder (theoremHeader)
open private root_digest from Proof.K.ExportCore.SetupReplay

private def infoHeader (tag size : F) : Digest := [tag, size, 0, 0, 0, 0, 0, 0]

private def StaticInfo (log : Log) (info : Digest) : Prop :=
  ∃ (tag size : F) (rest : List Digest), tag ≠ 66 ∧
    Absorb log zero (infoHeader tag size :: rest) info

private theorem staticInfo_ne {log : Log} {info t : Digest} {arity : Nat}
    (good : ¬Bad log) (s : StaticInfo log info)
    (theoremInfo : Absorb log zero [(theoremHeader 66 arity).toList, t] info) : False := by
  obtain ⟨tag, size, rest, ne, opened⟩ := s
  have eq := congrArg List.reverse
    (Chain.unique good (Absorb.chain opened Chain.start) (Absorb.chain theoremInfo Chain.start))
  simp only [List.append_nil, List.reverse_reverse] at eq
  have head := (List.cons.inj eq).1
  exact ne (congrArg (fun xs : Digest => xs.headD 0) head)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem staticLayout :
    SetupData.literals.size = 459 ∧
    SetupData.literals[0]? = some EndToEnd.zero ∧
    SetupData.literals[20]? = some (theoremHeader 73 0) ∧
    SetupData.literals[457]? = some (theoremHeader 72 1) ∧
    SetupData.literals[458]? = some (theoremHeader 72 2) ∧
    SetupData.steps[19]? = some (0, 20) ∧
    SetupData.steps[9199]? = some (0, 457) ∧
    SetupData.steps[9235]? = some (0, 458) ∧
    SetupData.steps[9200]? = some (9658, 9657) ∧
    SetupData.steps[9210]? = some (9658, 9668) ∧
    SetupData.steps[9236]? = some (9694, 9693) ∧
    SetupData.steps[9263]? = some (9658, 9721) ∧
    SetupData.roots[19]? = some 478 ∧
    SetupData.roots[108]? = some 9659 ∧
    SetupData.roots[113]? = some 9669 ∧
    SetupData.roots[118]? = some 9695 ∧
    SetupData.roots[123]? = some 9722 := by
  repeat' apply And.intro
  all_goals try rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]
  all_goals rfl

attribute [local irreducible] SetupData.literals SetupData.steps SetupData.roots

private theorem static_slot {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) (slot : Nat)
    (member : slot ∈ [304, 1728, 1808, 1888, 1968]) :
    StaticInfo log (paramDigest params slot) := by
  obtain ⟨size, z, fact, one, two, h0, h1, h2, q0, q1, q2, q3, r, r0, r1, r2, r3⟩ := staticLayout
  have hf := replay.step _ _ _ h0
  have ho := replay.step _ _ _ h1
  have ht := replay.step _ _ _ h2
  rw [size, replay.literal _ _ z, replay.literal _ _ fact] at hf
  rw [size, replay.literal _ _ z, replay.literal _ _ one] at ho
  rw [size, replay.literal _ _ z, replay.literal _ _ two] at ht
  have a := replay.step _ _ _ q0
  have b := replay.step _ _ _ q1
  have c := replay.step _ _ _ q2
  have d := replay.step _ _ _ q3
  rw [size] at a b c d
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · rw [show 304 = 16 * 19 by rfl, root_digest replay r]
    exact ⟨73, 0, [], by decide, .step hf .done⟩
  · rw [show 1728 = 16 * 108 by rfl, root_digest replay r0]
    exact ⟨72, 1, [_], by decide, .step ho (.step a .done)⟩
  · rw [show 1808 = 16 * 113 by rfl, root_digest replay r1]
    exact ⟨72, 1, [_], by decide, .step ho (.step b .done)⟩
  · rw [show 1888 = 16 * 118 by rfl, root_digest replay r2]
    exact ⟨72, 2, [_], by decide, .step ht (.step c .done)⟩
  · rw [show 1968 = 16 * 123 by rfl, root_digest replay r3]
    exact ⟨72, 1, [_], by decide, .step ho (.step d .done)⟩

private def dynamicAir (air : Nat) : Bool :=
  [201, 202, 203, 204, 212, 213, 214, 242].contains air

private def staticSlot (route : Route) : Option Nat :=
  match route.computation with
  | .chain _ _ (.params slot) _ _ => some slot
  | .quotient slot => some (slot - 16)
  | _ => none

private theorem slots :
    routes.all (fun r => dynamicAir r.air ||
      (staticSlot r).any (fun n => [304, 1728, 1808, 1888, 1968].contains n)) = true := by decide

/-- Only point admissions and block member exports remain after checking
the theorem interface against the static INFO_FACT and INFO_QUOT slots. -/
theorem theorem_route {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    {route : Route} {r : Frame} {t : Digest} {arity : Nat}
    (replay : SetupReplay arena params log) (good : ¬Bad log) (listed : route ∈ routes)
    (opened : Absorb log zero [(theoremHeader 66 arity).toList, t]
      (route.entry params r).info) :
    route.air ∈ [201, 202, 203, 204, 212, 213, 214, 242] := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp slots route listed) with dyn | stat
  · simpa only [dynamicAir, List.contains_iff_mem] using dyn
  exfalso
  refine staticInfo_ne good ?_ opened
  cases h : route.computation with
  | quotient slot =>
    simp only [staticSlot, h, Option.any_some, List.contains_iff_mem] at stat
    simpa only [Route.entry, h] using static_slot replay _ stat
  | chain reg addr info axiomSet state =>
    cases info with
    | row => simp [staticSlot, h] at stat
    | params slot =>
      simp only [staticSlot, h, Option.any_some, List.contains_iff_mem] at stat
      have read : (Limbs.params slot).read params r = paramDigest params slot := by
        simp [Limbs.read, Limbs.exprs, paramDigest, List.map_map, Function.comp_def, total]
      simpa only [Route.entry, h, read] using static_slot replay slot stat

end VLean.K.ExportCore
