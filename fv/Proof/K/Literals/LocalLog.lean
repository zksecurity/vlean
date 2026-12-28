import Proof.K.Literals.Payload
import Proof.K.Literals.Compression

set_option autoImplicit false
namespace VLean.K.Literals
open Swirl J0

private def eventCall (e : Event) : Option Call :=
  let ((bus, msg), count) := e
  if bus = 2 ∧ count = 1 ∧ msg.length = 24 then
    let left := msg.take 8
    let right := (msg.drop 8).take 8
    let raw := msg.drop 16
    some ⟨left, right, List.zipWith (· + ·) raw left⟩
  else none

/-- The sublog read directly from the batch's unit compression events. -/
def localLog (events : List Event) : Log := events.filterMap eventCall

theorem localLog_logged (events : List Event) : UnitCompressLogged (localLog events) events := by
  intro l r raw hl hr hw event
  refine List.mem_filterMap.mpr ⟨_, event, ?_⟩
  have takeL : (l ++ (r ++ raw)).take 8 = l := by
    rw [← hl, List.take_left]
  have dropL : (l ++ (r ++ raw)).drop 8 = r ++ raw := by
    rw [← hl, List.drop_left]
  have takeR : (r ++ raw).take 8 = r := by rw [← hr, List.take_left]
  have dropR : (r ++ raw).drop 8 = raw := by rw [← hr, List.drop_left]
  have dropRaw : (l ++ (r ++ raw)).drop 16 = raw := by
    rw [show 16 = 8 + 8 from rfl, ← List.drop_drop, dropL, dropR]
  simp [eventCall, hl, hr, hw, List.append_assoc, takeL, dropL, takeR, dropRaw]

theorem localLog_subset {events : List Event} {log : Log} (compress : UnitCompressLogged log events)
    {call : Call} (mem : call ∈ localLog events) : call ∈ log := by
  obtain ⟨⟨⟨bus, msg⟩, count⟩, he, hc⟩ := List.mem_filterMap.mp mem
  dsimp only [eventCall] at hc
  split at hc
  · next check =>
    obtain ⟨rfl, rfl, len⟩ := check
    have result := Option.some.inj hc
    subst call
    let l := msg.take 8
    let r := (msg.drop 8).take 8
    let raw := msg.drop 16
    have msgEq : l ++ r ++ raw = msg := by
      simp only [l, r, raw, List.append_assoc]
      rw [show msg.drop 16 = (msg.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop,
        List.take_append_drop]
    exact compress l r raw (by simp [l, len]) (by simp [r, len]) (by simp [raw, len]) (msgEq ▸ he)
  · contradiction

theorem Absorb.in_log {events : List Event} {log : Log} (compress : UnitCompressLogged log events)
    {start out : Digest} {bs : List Digest} (h : Absorb (localLog events) start bs out) :
    Absorb log start bs out := by
  induction h with
  | done => exact .done
  | step mem _ ih => exact .step (localLog_subset compress mem) ih

theorem Opening.in_log {events : List Event} {log : Log} (compress : UnitCompressLogged log events)
    {tag count : F} {out : Digest} {xs : List F}
    (h : Opening (localLog events) tag count out xs) : Opening log tag count out xs := by
  obtain ⟨inline, tail, hash, eq⟩ := h.blocks
  exact ⟨⟨inline, tail, Absorb.in_log compress hash, eq⟩, h.length⟩

end VLean.K.Literals
