import Proof.EndToEnd.TheoremRow
import Spec.TermAdmission.Admitted

/-! A successful consumer preflight discharges the reserved-name premise
of point admission for the target. Its universe count is small enough to
read the AIR's arity column as a natural number. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open Core.Admission
open private resolveClaim reservedTarget from Proof.EndToEnd.Encoder
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule
open private preimage from Proof.EndToEnd.Encoder.Term

set_option maxHeartbeats 600000 in
private theorem reserved_covered : Reserved.protectedNames.all reservedTarget = true := by
  cbv

private theorem target_ok {c : Claim} {order : List ConLeche.Declaration}
    (h : resolveClaim c = some order) : c.target.name ∉ Reserved.protectedNames := by
  intro member
  have reserved := List.all_eq_true.mp reserved_covered _ member
  unfold resolveClaim at h
  obtain ⟨_, guardOk, _⟩ := Option.bind_eq_some_iff.mp h
  simp [reserved] at guardOk

private theorem fields_small {tag n result : Nat} {fields refs : List Nat} {start finish : Schedule}
    (h : (object tag fields refs).run start = some (result, finish)) (mem : n ∈ fields) :
    n < 2 ^ 30 := by
  obtain ⟨_, _, built, _⟩ := build_bind_iff.mp h
  simp only [objectPreimage, preimage] at built
  obtain ⟨_, _, _, run⟩ := build_bind_iff.mp built
  obtain ⟨_, _, ok, _⟩ := build_bind_iff.mp run
  have checked : (small tag && decide (fields.length ≤ 7) && fields.all small) = true := by
    by_contra bad
    rw [Bool.not_eq_true] at bad
    rw [bad] at ok
    cases ok
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 n mem)

private theorem arity_small {tag n result : Nat} {refs : List Ref} {start finish : Schedule}
    (h : (object tag [n] refs).run start = some (result, finish)) : n < 2 ^ 30 :=
  fields_small h List.mem_cons_self

theorem claimProgram_target {c : Claim} {a i : Ref} {s : Schedule}
    (h : claimProgram c = some ((a, i), s)) :
    c.target.name ∉ Reserved.protectedNames ∧
    c.target.levelParams.Nodup ∧ c.target.levelParams.length < 2 ^ 30 := by
  obtain ⟨order, addresses, _, resolved, _, target⟩ := claimProgram_resolvedBuild h
  obtain ⟨_, _, _, rest⟩ := build_bind_iff.mp target
  obtain ⟨_, _, term, rest⟩ := build_bind_iff.mp rest
  obtain ⟨_, _, addr, _⟩ := build_bind_iff.mp rest
  refine ⟨target_ok resolved, ?_, fields_small addr (by simp)⟩
  obtain ⟨_, _, ok, _⟩ := build_bind_iff.mp term
  by_contra no
  simp [require, no] at ok

end VLean.EndToEnd.Encoder

namespace VLean.EndToEnd
open Core.Admission Swirl

theorem TargetColumns.fields {log : J0.Log} {c : Claim} {e : K.Entry} {r : Frame}
    (h : TargetColumns log c e r) :
    c.target.name ∉ Reserved.protectedNames ∧ c.target.levelParams.Nodup ∧
    (cell r.cur 32).val = c.target.levelParams.length := by
  obtain ⟨arity, _, _, _, _, _, _, _, _, _, _, _, _, run, _⟩ := h
  obtain ⟨name, distinct, small⟩ := Encoder.claimProgram_target run.program
  refine ⟨name, distinct, ?_⟩
  rw [arity]
  exact Nat.mod_eq_of_lt (by omega : c.target.levelParams.length < 2013265921)

end VLean.EndToEnd
