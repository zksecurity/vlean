import Proof.K.Nested.Generator.Minor

/-! The prefix rows (buses 363 and 372): the recorded binder of every slot is
the type con-leche's `prefixBinders` generates for it. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl Expressions Core
open Core.Families.Nested.PublicCheck
open CoreSoundness
open Judgment.Normal (Active)
open LevelNorm (Member Split on eq need natural)
open Shift (readTerm readTerms)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {block first : F} {C : Cert}

/-- The binder which `prefixBinders` generates for slot `s`. -/
def slotBinder (g : ConLeche.ClassGen) (s : Nat) : Option ConLeche.Expr :=
  let depth := g.nP + s
  match g.slots.getD s default with
  | .motive _ =>
    let i := ((List.range s).filter fun s' =>
      match g.slots.getD s' default with | .motive _ => true | _ => false).length
    g.motiveTy i depth
  | .minor i ctor _ => do
    let x ← (g.ctors.getD i []).find? (·.cv.name == ctor)
    g.minorTy i x depth

theorem prefixBinders_eq (g : ConLeche.ClassGen) :
    g.prefixBinders = (do
      let binders ← (List.range g.slots.length).mapM (slotBinder g)
      pure (g.params.map g.binder ++ binders)) := rfl

theorem motives_getD {slots : List ConLeche.ClassSlot} {s : Nat} (inside : s ≤ slots.length) :
    ((List.range s).filter fun s' =>
      match slots.getD s' default with | .motive _ => true | _ => false) = motives slots s := by
  refine List.filter_congr fun i mem => ?_
  have below : i < slots.length := (List.mem_range.mp mem).trans_le inside
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below]
  rcases slots[i] with _ | _ <;> rfl

/-- Slot `s` is generated, and its binder is the recorded one. -/
def SlotOk (C : Cert) (s : Nat) : Prop :=
  s < C.read.slots.length ∧
    ∃ e, slotBinder C.gen s = some e ∧ C.pre[C.shape.nP + s]? = some e

/-- `NpPreOk`: the recorded binder of slot `s` is the generated one. -/
theorem npPreOk_of_request (S : Setting key params pvs heights traces events d block first C)
    {s : F} (sent : Unit events 363 [block, first, s]) : SlotOk C s.val := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [preMotive, preMinor]) (by simp [buses])
      (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [preMotive, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl⟩ := msg
    obtain ⟨numParams, _, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 65, cell r.cur 82,
        cell r.cur 121, cell r.cur 118, cell r.cur 103, cell r.cur 91, cell r.cur 88, cell r.cur 106,
        cell r.cur 94, cell r.cur 112, cell r.cur 97, cell r.cur 100, cell r.cur 109, cell r.cur 115,
        cell r.cur 124, cell r.cur 130, cell r.cur 85, cell r.cur 127] from live.request (bus := 222)
        (message := [c 65, c 82, c 121, c 118, c 103, c 91, c 88, c 106, c 94, c 112, c 97, c 100,
        c 109, c 115, c 124, c 130, c 85, c 127]) (by decide))
    obtain ⟨pre, _⟩ := S.reads.prefix_ (show Unit events 224 [cell r.cur 65, cell r.cur 82,
        cell r.cur 186, cell r.cur 193] from live.request (bus := 224) (message := [c 65, c 82, c 186,
        c 193]) (by decide))
    obtain ⟨_, slot⟩ := S.reads.motive (show Unit events 230 [cell r.cur 65, cell r.cur 82,
        cell r.cur 200, 1, cell r.cur 137, cell r.cur 161, cell r.cur 75, cell r.cur 72, cell r.cur 210,
        cell r.cur 174] from live.request (bus := 230) (message := [c 65, c 82, c 200, k 1, c 137,
        c 161, c 75, c 72, c 210, c 174]) (by decide))
    have dropped := S.helpers.drop (show Unit events 198 [cell r.cur 186, cell r.cur 103,
        cell r.cur 203] from live.request (bus := 198) (message := [c 186, c 103, c 203]) (by decide))
    have entry := S.helpers.get (show Unit events 8 [cell r.cur 203, cell r.cur 200,
        cell r.cur 177] from live.request (bus := 8) (message := [c 203, c 200, c 177]) (by decide))
    have positions := S.reads.motivePositions (show Unit events 351 [cell r.cur 65, cell r.cur 82,
        cell r.cur 200, cell r.cur 167] from live.request (bus := 351) (message := [c 65, c 82, c 200,
        c 167]) (by decide))
    have type := npMotiveTy_of_request S (show Unit events 359 [cell r.cur 65, cell r.cur 82,
        cell r.cur 171, cell r.cur 103 + cell r.cur 200, cell r.cur 177] from live.request (bus := 359)
        (message := [c 65, c 82, c 171, c 103 +ₑ c 200, c 177]) (by decide))
    have depth : ((cell r.cur 103) + (cell r.cur 200)).val = C.shape.nP + (cell r.cur 200).val := by
      rw [val_add (live.natBound (col := 103) (by decide)) (live.natBound (col := 200) (by decide)),
          numParams]
    have inside := (List.getElem?_eq_some_iff.mp slot).1
    have ordinal := ((show (readA C d traces (cell r.cur 167)).length = (cell r.cur 171).val ∧
        (cell r.cur 171).val < 2 ^ 28 from array_length S.store live (start := 167) (by decide))).1
    rw [positions, List.length_map] at ordinal
    rw [depth, ← ordinal] at type
    rw [dropped, pre, numParams, List.getElem?_drop] at entry
    refine ⟨inside, _, ?_, entry⟩
    simp only [slotBinder, show C.gen.slots = C.read.slots from rfl, motives_getD inside.le]
    simp only [List.getD_eq_getElem?_getD, slot, Option.getD_some]
    exact type
  · simp only [preMinor, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl⟩ := msg
    obtain ⟨numParams, _, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 65, cell r.cur 82,
        cell r.cur 121, cell r.cur 118, cell r.cur 103, cell r.cur 91, cell r.cur 88, cell r.cur 106,
        cell r.cur 94, cell r.cur 112, cell r.cur 97, cell r.cur 100, cell r.cur 109, cell r.cur 115,
        cell r.cur 124, cell r.cur 130, cell r.cur 85, cell r.cur 127] from live.request (bus := 222)
        (message := [c 65, c 82, c 121, c 118, c 103, c 91, c 88, c 106, c 94, c 112, c 97, c 100,
        c 109, c 115, c 124, c 130, c 85, c 127]) (by decide))
    obtain ⟨pre, _⟩ := S.reads.prefix_ (show Unit events 224 [cell r.cur 65, cell r.cur 82,
        cell r.cur 179, cell r.cur 186] from live.request (bus := 224) (message := [c 65, c 82, c 179,
        c 186]) (by decide))
    obtain ⟨_, slot, _⟩ := S.reads.minor (show Unit events 230 [cell r.cur 65, cell r.cur 82,
        cell r.cur 193, 0, cell r.cur 137, cell r.cur 161, cell r.cur 75, cell r.cur 72, cell r.cur 203,
        cell r.cur 167] from live.request (bus := 230) (message := [c 65, c 82, c 193, k 0, c 137,
        c 161, c 75, c 72, c 203, c 167]) (by decide))
    have dropped := S.helpers.drop (show Unit events 198 [cell r.cur 179, cell r.cur 103,
        cell r.cur 196] from live.request (bus := 198) (message := [c 179, c 103, c 196]) (by decide))
    have entry := S.helpers.get (show Unit events 8 [cell r.cur 196, cell r.cur 193,
        cell r.cur 170] from live.request (bus := 8) (message := [c 196, c 193, c 170]) (by decide))
    obtain ⟨xs, y, row, at_, found⟩ := npPreFind_of_request S (show Unit events 364 [cell r.cur 65,
        cell r.cur 82, cell r.cur 72, cell r.cur 203, 0, cell r.cur 227] from live.request (bus := 364)
        (message := [c 65, c 82, c 72, c 203, k 0, c 227]) (by decide))
    obtain ⟨x, position, type⟩ := npMinorTy_of_request S (show Unit events 361 [cell r.cur 65,
        cell r.cur 82, cell r.cur 72, cell r.cur 227, cell r.cur 103 + cell r.cur 193,
        cell r.cur 170] from live.request (bus := 361) (message := [c 65, c 82, c 72, c 227,
        c 103 +ₑ c 193, c 170]) (by decide))
    obtain rfl : y = x := by
      simp only [Cert.ctor, row, Option.bind_some, at_, Option.some.injEq] at position
      exact position
    have depth : ((cell r.cur 103) + (cell r.cur 193)).val = C.shape.nP + (cell r.cur 193).val := by
      rw [val_add (live.natBound (col := 103) (by decide)) (live.natBound (col := 193) (by decide)),
          numParams]
    have inside := (List.getElem?_eq_some_iff.mp slot).1
    rw [depth] at type
    rw [dropped, pre, numParams, List.getElem?_drop] at entry
    refine ⟨inside, _, ?_, entry⟩
    rw [show (0 : F).val = 0 from rfl, List.drop_zero] at found
    simp only [slotBinder, show C.gen.slots = C.read.slots from rfl, show C.gen.ctors = C.ctors from
        rfl,
      List.getD_eq_getElem?_getD, slot, row, Option.getD_some, found, Option.bind_eq_bind,
          Option.bind_some]
    exact type

/-- `NpPreAll`: every slot below `n` is generated. -/
theorem npPreAll_of_request (S : Setting key params pvs heights traces events d block first C)
    {n : F} (sent : Unit events 372 [block, first, n]) : ∀ s < n.val, SlotOk C s := by
  induction rank : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [preallNil, preallStep])
        (by simp [buses]) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · simp only [preallNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨-, -, rfl⟩ := msg
      subst rank
      exact fun s h => absurd h (Nat.not_lt_zero s)
    · simp only [preallStep, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 37) (by decide))
      rw [val_succ small] at rank
      have prior := ih (cell r.cur 37).val (by omega) (show Unit events 372 [cell r.cur 27,
          cell r.cur 34, cell r.cur 37] from live.request (bus := 372) (message := [c 27, c 34, c 37])
          (by decide)) rfl
      have own := npPreOk_of_request S (show Unit events 363 [cell r.cur 27, cell r.cur 34,
          cell r.cur 37] from live.request (bus := 363) (message := [c 27, c 34, c 37]) (by decide))
      intro s below
      rcases Nat.lt_succ_iff_lt_or_eq.mp (rank ▸ below) with less | rfl
      · exact prior s less
      · exact own

/-- When every slot is generated, the recorded prefix is `prefixBinders`. -/
theorem prefixBinders_of_slots (all : ∀ s < C.read.slots.length, SlotOk C s)
    (params : C.pre.take C.shape.nP = C.params.map C.gen.binder)
    (size : C.pre.length = C.shape.nP + C.read.slots.length) :
    C.gen.prefixBinders = some C.pre := by
  have mapped (m : Nat) (inside : m ≤ C.read.slots.length) :
      (List.range m).mapM (slotBinder C.gen) = some ((C.pre.drop C.shape.nP).take m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨_, e, generated, stored⟩ := all m inside
      rw [← List.getElem?_drop] at stored
      rw [List.range_succ, List.mapM_append, ih (by omega), List.take_add_one, stored]
      simp [generated]
  rw [prefixBinders_eq, show C.gen.slots = C.read.slots from rfl, mapped _ le_rfl]
  have rest : (C.pre.drop C.shape.nP).take C.read.slots.length = C.pre.drop C.shape.nP := by
    rw [List.take_of_length_le]
    rw [List.length_drop]
    omega
  simp only [rest, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rw [show C.gen.params = C.params from rfl, ← params, List.take_append_drop]

end VLean.K.Nested.Generator
