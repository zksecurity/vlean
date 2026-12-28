import Proof.K.Nested.Formation.SourceGroup.Inventory
import Proof.K.Imports

/-! The meaning of a block specification prefix on bus 250.

A request for `(u, np, count, index, state)` is answered by a row of AIR 208.
Following the rows down to index zero gives `index` digests, and `state` is
the hash of the block header `[52, u, np, count]` followed by these digests
in order. Every compression on the way is in the log.

The index of a step row is not zero, so the index of its own request is one
less as a natural number. This needs no bound on the index. Nothing relates
the index to `count`: the chain may run past `count`, and the provider answers
at every index. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SourceGroup
open Swirl J0 Expressions
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The header of a block root: its tag and the scalars `u`, `np` and `count`. -/
def blockHeader (u np count : F) : Digest := [52, u, np, count, 0, 0, 0, 0]

/-- `state` hashes the block header and then `specs` in order, and every
digest is eight limbs wide. -/
structure Opens (log : Log) (u np count : F) (specs : List Digest) (state : Digest) : Prop where
  chain : Absorb log zero (blockHeader u np count :: specs) state
  width : ∀ s ∈ specs, s.length = 8
  stateWidth : state.length = 8

theorem pred_val {x : F} (nonzero : x ≠ 0) : ((-1 : F) + x).val + 1 = x.val := by
  have pos : x.val ≠ 0 := fun z => nonzero (Fin.ext z)
  have minus : ((-1 : F)).val = 2013265920 := rfl
  rw [Fin.val_add, minus]
  omega

theorem absorb_snoc {log : Log} {start stop out x : Digest} {bs : List Digest}
    (h : Absorb log start bs stop) (call : (⟨stop, x, out⟩ : Call) ∈ log) :
    Absorb log start (bs ++ [x]) out := by
  induction h with
  | done => exact .step call .done
  | step h _ ih => exact .step h (ih call)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}

/-- The selected row of AIR 208 behind a request. -/
theorem row_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {u np count index : F} {state : Digest}
    (sent : ((250, [u, np, count, index] ++ state), (1 : F)) ∈ events) :
    ∃ r, Active params events prefixRow r ∧ cell r.cur 1 = u ∧ cell r.cur 2 = np ∧
      cell r.cur 3 = count ∧ cell r.cur 4 = index ∧ L.cols r.cur 10 8 = state := by
  obtain ⟨m, among, r, live, msg⟩ := provider_of_request batch checked (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  have parts : [cell r.cur 1, cell r.cur 2, cell r.cur 3, cell r.cur 4] ++ L.cols r.cur 10 8 =
      [u, np, count, index] ++ state := msg
  obtain ⟨scalars, digest⟩ := List.append_inj parts rfl
  simp only [List.cons.injEq, and_true] at scalars
  exact ⟨r, live, scalars.1, scalars.2.1, scalars.2.2.1, scalars.2.2.2, digest⟩

private theorem cols_eq {r : Frame} {left right : Nat}
    (same : ∀ i < 8, cell r.cur (left + i) = cell r.cur (right + i)) :
    L.cols r.cur left 8 = L.cols r.cur right 8 := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have small : i < 8 := by simpa using hi
  simp only [L.cols, List.getElem_map, List.getElem_range', Nat.one_mul, same i small]

/-- A request on bus 250 at `index` has `index` digests behind it, and its
state hashes the block header and these digests in order. -/
theorem prefix_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (compress : UnitCompressLogged log events)
    {u np count index : F} {state : Digest}
    (sent : ((250, [u, np, count, index] ++ state), (1 : F)) ∈ events) :
    ∃ specs : List Digest, specs.length = index.val ∧ Opens log u np count specs state := by
  generalize size : index.val = n
  induction n using Nat.strong_induction_on generalizing index state with
  | _ n ih =>
  obtain ⟨r, live, rfl, rfl, rfl, rfl, rfl⟩ := row_of_request batch checked sent
  have on : cell r.cur 0 = 1 := live.live
  have product := live.zero (e := LevelNorm.on 0 (.mul (c 4) (c 7))) (by decide)
  have inverse := live.zero
    (e := LevelNorm.on 0 (.sub (.mul (c 4) (c 8)) (.add (k 1) (.mul (c 7) (k (-1)))))) (by decide)
  have base := live.zero (e := .sub (.mul (c 0) (c 7)) (c 9)) (by decide)
  simp only [LevelNorm.on, total, on, Fin.one_mul] at product inverse base
  by_cases first : cell r.cur 4 = 0
  · have flag : cell r.cur 9 = 1 := by
      rw [first] at inverse
      grind
    have copy : L.cols r.cur 10 8 = L.cols r.cur 18 8 := cols_eq fun i small => by
      have z := live.zero (e := .mul (c 9) (.sub (c (10 + i)) (c (18 + i))))
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr small, rfl⟩)))
      simp only [total, flag, Fin.one_mul] at z
      grind
    have asked := live.send (it := headerRequest) (by decide)
    have event : ((2, zero ++ blockHeader (cell r.cur 1) (cell r.cur 2) (cell r.cur 3) ++
        L.cols r.cur 18 8), cell r.cur 9) ∈ events := asked
    rw [flag] at event
    have call := compress _ _ _ (by decide) (by simp [blockHeader]) (by simp) event
    have feed : List.zipWith (· + ·) (L.cols r.cur 18 8) zero = L.cols r.cur 18 8 := by
      apply List.ext_getElem (by simp [zero])
      intro j _ _
      simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
    rw [feed, ← copy] at call
    refine ⟨[], ?_, ⟨.step call .done, fun _ mem => (nomatch mem), L.cols_length _ _ _⟩⟩
    rw [← size, first]
    rfl
  · have closed : cell r.cur 7 = 0 := ((babyBear_mul_eq_zero _ _).mp product).resolve_left first
    have flag : cell r.cur 9 = 0 := by
      rw [closed] at base
      grind
    have live' : total params r step = 1 := by
      simp only [step, total, on, flag]
      grind
    have copy : L.cols r.cur 42 8 = L.cols r.cur 10 8 := cols_eq fun i small => by
      have z := live.zero (e := .mul step (.sub (c (42 + i)) (c (10 + i))))
        (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr small, rfl⟩))
      simp only [total] at z live'
      rw [live', Fin.one_mul] at z
      grind
    have asked := live.send (it := priorRequest) (by decide)
    have older : ((250, [cell r.cur 1, cell r.cur 2, cell r.cur 3, (-1 : F) + cell r.cur 4] ++
        L.cols r.cur 26 8), total params r step) ∈ events := asked
    rw [live'] at older
    obtain ⟨specs, len, opened⟩ := ih _ (by have := pred_val first; omega) older rfl
    have squeezed := live.send (it := compressRequest) (by decide)
    let raw := (List.range 8).map (fun i => cell r.cur (42 + i) + cell r.cur (26 + i) * (-1))
    have event : ((2, L.cols r.cur 26 8 ++ L.cols r.cur 34 8 ++ raw), total params r step) ∈ events :=
      squeezed
    rw [live'] at event
    have call := compress _ _ _ (by simp) (by simp) (by simp [raw]) event
    have feed : List.zipWith (· + ·) raw (L.cols r.cur 26 8) = L.cols r.cur 42 8 := by
      apply List.ext_getElem (by simp [raw])
      intro j hj _
      simp only [raw, L.cols, List.getElem_zipWith, List.getElem_map, List.getElem_range,
        List.getElem_range', Nat.one_mul]
      grind
    rw [feed, copy] at call
    refine ⟨specs ++ [L.cols r.cur 34 8], ?_, ⟨?_, ?_, L.cols_length _ _ _⟩⟩
    · rw [List.length_append, len, List.length_singleton, ← size]
      exact pred_val first
    · rw [← List.cons_append]
      exact absorb_snoc opened.chain call
    · intro s mem
      rcases List.mem_append.mp mem with old | new
      · exact opened.width s old
      · rw [List.mem_singleton.mp new]
        exact L.cols_length _ _ _

end VLean.K.Nested.Formation.SourceGroup
