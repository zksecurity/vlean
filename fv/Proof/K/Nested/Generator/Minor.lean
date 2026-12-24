import Proof.K.Nested.Generator.Types

/-! The minor premise types (bus 361) and their inductive hypotheses (bus
362). The rows build the hypotheses field by field; con-leche maps over the
list of recursive fields. `minorIhs` is con-leche's list for the fields below a
bound, and `minorIhs_succ` is the step of the rows. -/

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

/-! ## Maps over positions -/

private theorem mapM_congr {α β : Type} {f g : α → Option β} {l : List α} (same : ∀ x ∈ l, f x = g x) :
    l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, List.mapM_cons, same x (.head _), ih fun y mem => same y (.tail _ mem)]

theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {ys : List β}
    (mapped : l.mapM f = some ys) : ys.length = l.length := by
  induction l generalizing ys with
  | nil => simp at mapped; simp [← mapped]
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨y, _, zs, rest, rfl⟩ := mapped
    simp [ih rest]

/-- One more element of a map over the positions of a list. -/
theorem mapM_range_snoc {α β : Type} [Inhabited α] (f : Nat → α → Option β) (l : List α) (a : α)
    {ys : List β} {y : β} (prior : (List.range l.length).mapM (fun n => f n (l.getD n default)) =
        some ys)
    (last : f l.length a = some y) :
    (List.range (l ++ [a]).length).mapM (fun n => f n ((l ++ [a]).getD n default)) = some (ys ++ [y]) :=
        by
  have front : (List.range l.length).mapM (fun n => f n ((l ++ [a]).getD n default)) = some ys := by
    rw [← prior]
    refine mapM_congr fun n mem => ?_
    have inside := List.mem_range.mp mem
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left inside]
  simp only [List.getD_eq_getElem?_getD] at front
  simp [List.length_append, List.range_succ, List.mapM_append, front, List.getD_eq_getElem?_getD, last]

/-! ## Motive variables -/

theorem motives_eq (slots : List ConLeche.ClassSlot) (i : Nat) :
    (motives slots slots.length)[i]? = ConLeche.ClassRead.motiveSlot ⟨slots, []⟩ i := by
  unfold motives ConLeche.ClassRead.motiveSlot
  congr 2
  funext s
  rcases slots[s]? with _ | ⟨_ | _⟩ <;> rfl

/-- The lookups of a class's motive position give its motive variable. -/
theorem motVar_eq (S : Setting key params pvs heights traces events d block first C)
    {nSlots mp i e : F} {n : Nat} (count : nSlots.val = C.read.slots.length)
    (positions : Unit events 351 [block, first, nSlots, mp]) (entry : Unit events 8 [mp, i, e])
    (index : readE C d traces e = .bvar n) : C.gen.motVar i.val = C.gen.slotVar n := by
  have read := S.reads.motivePositions positions
  have at_ := S.helpers.get entry
  rw [read, count, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨n', found, same⟩ := at_
  rw [index] at same
  cases same
  rw [motives_eq] at found
  rw [ConLeche.ClassGen.motVar, show C.gen.slots = C.read.slots from rfl, found]
  rfl

/-! ## The inductive hypotheses -/

/-- The recursive fields below `n`, with their classes and telescopes. -/
def recursiveFields (kinds : List ConLeche.ClassField) (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range n).filterMap fun i =>
    match kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none

theorem recursiveFields_ordinary {kinds : List ConLeche.ClassField} {n : Nat}
    (at_ : kinds[n]? = some .ordinary) : recursiveFields kinds (n + 1) = recursiveFields kinds n := by
  simp [recursiveFields, List.range_succ, List.filterMap_append, List.getD_eq_getElem?_getD, at_]

theorem recursiveFields_recursive {kinds : List ConLeche.ClassField} {n t tele : Nat}
    (at_ : kinds[n]? = some (.recursive t tele)) :
    recursiveFields kinds (n + 1) = recursiveFields kinds n ++ [(n, t, tele)] := by
  simp [recursiveFields, List.range_succ, List.filterMap_append, List.getD_eq_getElem?_getD, at_]

/-- The inductive hypothesis of one recursive field, opened at `e`. -/
def minorIh (g : ConLeche.ClassGen) (fvs ws : List ConLeche.Expr) (e : Nat) (field : Nat × Nat × Nat) :
    Option ConLeche.Expr := do
  let (i, t, tele) := field
  let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
  pure (ConLeche.closeTelescope (xs.map g.binder) e
    (ConLeche.Expr.mkAppN (g.motVar t) (idx ++ [ConLeche.Expr.mkAppN (fvs.getD i default) xs])))

/-- The inductive hypotheses of the recursive fields below `n`. -/
def minorIhs (g : ConLeche.ClassGen) (x : ConLeche.ClassCtor) (depth : Nat) (fvs ws : List ConLeche.Expr)
    (n : Nat) : Option (List ConLeche.Expr) :=
  (List.range (recursiveFields x.kinds n).length).mapM fun l =>
    minorIh g fvs ws (depth + x.nF + l) ((recursiveFields x.kinds n).getD l default)

theorem minorTy_eq (g : ConLeche.ClassGen) (i : Nat) (x : ConLeche.ClassCtor) (depth : Nat) :
    g.minorTy i x depth = (do
      let (fvs, res) ← ConLeche.openPisAtFvars x.nF x.tyD depth
      let ws ← ConLeche.targetPiDomsWith fvs x.tyN
      let ihs ← minorIhs g x depth fvs ws x.nF
      pure (ConLeche.closeTelescope (fvs.map g.binder ++ ihs) depth
        (ConLeche.Expr.mkAppN (g.motVar i) (res.getAppArgs.drop (g.cls.getD i default).nPc ++
          [ConLeche.Expr.mkAppN (.const x.cv.name (g.cls.getD i default).lvls)
            ((g.cls.getD i default).ds ++ fvs)])))) := rfl

/-- `NpMinorIhs`: the inductive hypotheses of the fields below `n`. -/
theorem npMinorIhs_of_request (S : Setting key params pvs heights traces events d block first C)
    {i j depth fvs ws n acc : F}
    (sent : Unit events 362 [block, first, i, j, depth, fvs, ws, n, acc])
    {x : ConLeche.ClassCtor} (at_ : C.ctor i.val j.val = some x) :
    minorIhs C.gen x depth.val (readA C d traces fvs) (readA C d traces ws) n.val =
      some (readA C d traces acc) := by
  induction rank : n.val using Nat.strong_induction_on generalizing n acc with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [minorihsNil, minorihsOrd, minorihsRec])
      (by simp [buses]) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · simp only [minorihsNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      rw [← rank, (array_nil (C := C) S.store live (start := 27) (by decide) (by decide))]
      rfl
    · simp only [minorihsOrd, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 57) (by decide))
      have prior := ih _ (by rw [← rank, val_succ small]; omega) (show Unit events 362 [cell r.cur 34,
          cell r.cur 47, cell r.cur 41, cell r.cur 60, cell r.cur 44, cell r.cur 50, cell r.cur 69,
          cell r.cur 57, cell r.cur 27] from live.request (bus := 362) (message := [c 34, c 47, c 41,
          c 60, c 44, c 50, c 69, c 57, c 27]) (by decide)) rfl
      obtain ⟨x', y, at', kind, code⟩ := S.reads.kind (show Unit events 235 [cell r.cur 34,
          cell r.cur 47, cell r.cur 41, cell r.cur 60, cell r.cur 57, 0, cell r.cur 63,
          cell r.cur 66] from live.request (bus := 235) (message := [c 34, c 47, c 41, c 60, c 57, k 0,
          c 63, c 66]) (by decide))
      obtain rfl : x' = x := Option.some.inj (at'.symm.trans at_)
      obtain rfl := code.1 rfl
      rw [← rank, val_succ small, minorIhs, recursiveFields_ordinary kind]
      exact prior
    · simp only [minorihsRec, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 188) (by decide))
      have prior := ih _ (by rw [← rank, val_succ small]; omega) (show Unit events 362 [cell r.cur 79,
          cell r.cur 117, cell r.cur 95, cell r.cur 207, cell r.cur 98, cell r.cur 120, cell r.cur 330,
          cell r.cur 188, cell r.cur 65] from live.request (bus := 362) (message := [c 79, c 117, c 95,
          c 207, c 98, c 120, c 330, c 188, c 65]) (by decide)) rfl
      obtain ⟨x', y, at', kind, code⟩ := S.reads.kind (show Unit events 235 [cell r.cur 79,
          cell r.cur 117, cell r.cur 95, cell r.cur 207, cell r.cur 188, 1, cell r.cur 297,
          cell r.cur 300] from live.request (bus := 235) (message := [c 79, c 117, c 95, c 207, c 188,
          k 1, c 297, c 300]) (by decide))
      obtain rfl : x' = x := Option.some.inj (at'.symm.trans at_)
      obtain rfl := code.2 rfl
      obtain ⟨_, x'', _, at'', _, _, nF, _⟩ := S.reads.genCtor (show Unit events 234 [cell r.cur 79,
          cell r.cur 117, cell r.cur 95, cell r.cur 207, cell r.cur 273, cell r.cur 267, cell r.cur 303,
          cell r.cur 312, cell r.cur 270] from live.request (bus := 234) (message := [c 79, c 117, c 95,
          c 207, c 273, c 267, c 303, c 312, c 270]) (by decide))
      obtain rfl : x'' = x' := Option.some.inj (at''.symm.trans at_)
      obtain ⟨numParams, _, count, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 79,
          cell r.cur 117, cell r.cur 172, cell r.cur 169, cell r.cur 154, cell r.cur 142,
          cell r.cur 139, cell r.cur 157, cell r.cur 145, cell r.cur 163, cell r.cur 148,
          cell r.cur 151, cell r.cur 160, cell r.cur 166, cell r.cur 175, cell r.cur 181,
          cell r.cur 136, cell r.cur 178] from live.request (bus := 222) (message := [c 79, c 117,
          c 172, c 169, c 154, c 142, c 139, c 157, c 145, c 163, c 148, c 151, c 160, c 166, c 175,
          c 181, c 136, c 178]) (by decide))
      have parts := npIhParts_of_request S (show Unit events 360 [cell r.cur 79, cell r.cur 117,
          cell r.cur 297, cell r.cur 300, cell r.cur 321,
          cell r.cur 69 + cell r.cur 98 + cell r.cur 267, cell r.cur 344, cell r.cur 191] from
          live.request (bus := 360) (message := [c 79, c 117, c 297, c 300, c 321,
          c 69 +ₑ c 98 +ₑ c 267, c 344, c 191]) (by decide))
      have field := S.helpers.get (show Unit events 8 [cell r.cur 120, cell r.cur 188,
          cell r.cur 108] from live.request (bus := 8) (message := [c 120, c 188, c 108]) (by decide))
      have walked := S.helpers.get (show Unit events 8 [cell r.cur 330, cell r.cur 188,
          cell r.cur 321] from live.request (bus := 8) (message := [c 330, c 188, c 321]) (by decide))
      have doms := S.helpers.annotations (show Unit events 175 [9, 0, 0, 0, cell r.cur 101,
          cell r.cur 210, cell r.cur 344, cell r.cur 337] from live.request (bus := 175) (message :=
          [k 9, k 0, k 0, k 0, c 101, c 210, c 344, c 337]) (by decide))
      have applied := S.helpers.apps (show Unit events 61 [cell r.cur 108, cell r.cur 344,
          cell r.cur 127] from live.request (bus := 61) (message := [c 108, c 344, c 127]) (by decide))
      have body := S.helpers.apps (show Unit events 61 [cell r.cur 239, cell r.cur 216,
          cell r.cur 86] from live.request (bus := 61) (message := [c 239, c 216, c 86]) (by decide))
      have closed := S.helpers.closeT (show Unit events 172 [cell r.cur 337, 0,
          cell r.cur 69 + cell r.cur 98 + cell r.cur 267, cell r.cur 86, cell r.cur 198] from
          live.request (bus := 172) (message := [c 337, k 0, c 69 +ₑ c 98 +ₑ c 267, c 86, c 198])
          (by decide))
      have var := (slotVar_at S.store live (var := 239) (sort := 251) (lv := 260) (nP := 154) (s := 248)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (live.natBound (by decide)) (live.natBound
          (by decide)) numParams S.levels)
      have motive := motVar_eq S count (show Unit events 351 [cell r.cur 79, cell r.cur 117,
          cell r.cur 163, cell r.cur 232] from live.request (bus := 351) (message := [c 79, c 117,
          c 163, c 232]) (by decide)) (show Unit events 8 [cell r.cur 232, cell r.cur 297,
          cell r.cur 223] from live.request (bus := 8) (message := [c 232, c 297, c 223])
          (by decide)) (bvar_at (C := C) S.store live (start := 223) (index := 248) (by decide)
          (by decide) (by decide))
      have arguments := (array_snoc (C := C) S.store live (start := 216) (prior := 191) (entry := 127)
          (by decide) (by decide) (by decide) (by decide))
      have result := (array_snoc (C := C) S.store live (start := 72) (prior := 65) (entry := 198)
          (by decide) (by decide) (by decide) (by decide))
      obtain ⟨length, bound⟩ := (show (readA C d traces (cell r.cur 65)).length = (cell r.cur 69).val ∧
          (cell r.cur 69).val < 2 ^ 28 from array_length S.store live (start := 65) (by decide))
      have size := mapM_length prior
      rw [List.length_range, length] at size
      have depth_ : ((cell r.cur 69) + (cell r.cur 98) + (cell r.cur 267)).val =
          (cell r.cur 98).val + x''.nF + (cell r.cur 69).val := by
        rw [val_add₃ bound (live.natBound (col := 98) (by decide)) (live.natBound (col := 267)
            (by decide)), nF]
        omega
      rw [depth_] at parts closed
      rw [← rank, val_succ small, minorIhs, recursiveFields_recursive kind, result]
      refine mapM_range_snoc _ _ _ prior ?_
      rw [← size]
      simp only [minorIh, List.getD_eq_getElem?_getD, walked, field, Option.getD_some, parts,
        Option.bind_eq_bind, Option.bind_some, motive]
      rw [closed, doms, body, var, arguments, applied]
      rfl

/-- `NpMinorTy`: the type of the minor premise of constructor `j` of class `i`. -/
theorem npMinorTy_of_request (S : Setting key params pvs heights traces events d block first C)
    {i j depth out : F} (sent : Unit events 361 [block, first, i, j, depth, out]) :
    ∃ x, C.ctor i.val j.val = some x ∧
      C.gen.minorTy i.val x depth.val = some (readE C d traces out) := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [minorty]) (by simp [buses]) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [minorty, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  obtain ⟨M, _, class_, _, lvls, ds, nPc, _⟩ := S.reads.cls (show Unit events 232 [cell r.cur 72,
      cell r.cur 147, cell r.cur 79, cell r.cur 218, cell r.cur 251, cell r.cur 126, cell r.cur 320,
      cell r.cur 317, cell r.cur 264, cell r.cur 311, cell r.cur 150] from live.request (bus := 232)
      (message := [c 72, c 147, c 79, c 218, c 251, c 126, c 320, c 317, c 264, c 311, c 150])
      (by decide))
  obtain ⟨_, x, _, at_, _, name, nF, _, tyD, tyN⟩ := S.reads.genCtor
      (show Unit events 234 [cell r.cur 72, cell r.cur 147, cell r.cur 79, cell r.cur 242,
      cell r.cur 376, cell r.cur 314, cell r.cur 400, cell r.cur 409, cell r.cur 373] from
      live.request (bus := 234) (message := [c 72, c 147, c 79, c 242, c 376, c 314, c 400, c 409,
      c 373]) (by decide))
  obtain ⟨numParams, _, count, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 72,
      cell r.cur 147, cell r.cur 202, cell r.cur 199, cell r.cur 184, cell r.cur 172, cell r.cur 169,
      cell r.cur 187, cell r.cur 175, cell r.cur 193, cell r.cur 178, cell r.cur 181, cell r.cur 190,
      cell r.cur 196, cell r.cur 205, cell r.cur 211, cell r.cur 166, cell r.cur 208] from
      live.request (bus := 222) (message := [c 72, c 147, c 202, c 199, c 184, c 172, c 169, c 187,
      c 175, c 193, c 178, c 181, c 190, c 196, c 205, c 211, c 166, c 208]) (by decide))
  have opened := S.helpers.opens (show Unit events 202 [cell r.cur 400, cell r.cur 314, cell r.cur 116,
      cell r.cur 159, cell r.cur 339] from live.request (bus := 202) (message := [c 400, c 314, c 116,
      c 159, c 339]) (by decide))
  have walked := S.helpers.piDoms (show Unit events 204 [cell r.cur 159, cell r.cur 409, cell r.cur 418,
      cell r.cur 348] from live.request (bus := 204) (message := [c 159, c 409, c 418, c 348])
      (by decide))
  have ihs := npMinorIhs_of_request S (show Unit events 362 [cell r.cur 72, cell r.cur 147,
      cell r.cur 79, cell r.cur 242, cell r.cur 116, cell r.cur 159, cell r.cur 418, cell r.cur 314,
      cell r.cur 65] from live.request (bus := 362) (message := [c 72, c 147, c 79, c 242, c 116, c 159,
      c 418, c 314, c 65]) (by decide)) at_
  have spine := (S.helpers.spine (show Unit events 15 [cell r.cur 339, cell r.cur 357,
      cell r.cur 332] from live.request (bus := 15) (message := [c 339, c 357, c 332]) (by decide))).2
  have indices := S.helpers.drop (show Unit events 198 [cell r.cur 332, cell r.cur 320,
      cell r.cur 366] from live.request (bus := 198) (message := [c 332, c 320, c 366]) (by decide))
  have fields := S.helpers.concat (show Unit events 60 [cell r.cur 126, cell r.cur 159,
      cell r.cur 91] from live.request (bus := 60) (message := [c 126, c 159, c 91]) (by decide))
  have built := S.helpers.apps (show Unit events 61 [cell r.cur 98, cell r.cur 91, cell r.cur 82] from
      live.request (bus := 61) (message := [c 98, c 91, c 82]) (by decide))
  have applied := S.helpers.apps (show Unit events 61 [cell r.cur 283, cell r.cur 257,
      cell r.cur 107] from live.request (bus := 61) (message := [c 283, c 257, c 107]) (by decide))
  have doms := S.helpers.annotations (show Unit events 175 [9, 0, 0, 0, cell r.cur 133, cell r.cur 245,
      cell r.cur 159, cell r.cur 140] from live.request (bus := 175) (message := [k 9, k 0, k 0, k 0,
      c 133, c 245, c 159, c 140]) (by decide))
  have binders := S.helpers.concat (show Unit events 60 [cell r.cur 140, cell r.cur 65,
      cell r.cur 119] from live.request (bus := 60) (message := [c 140, c 65, c 119]) (by decide))
  have closed := S.helpers.closeT (show Unit events 172 [cell r.cur 119, 0, cell r.cur 116,
      cell r.cur 107, cell r.cur 323] from live.request (bus := 172) (message := [c 119, k 0, c 116,
      c 107, c 323]) (by decide))
  have head := (const_at (C := C) S.store live (start := 98) (slot := 376) (us := 251) (by decide)
      (by decide) (by decide) (by decide))
  have var := (slotVar_at S.store live (var := 283) (sort := 295) (lv := 304) (nP := 184) (s := 292)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (live.natBound (by decide)) (live.natBound (by decide)) numParams S.levels)
  have motive := motVar_eq S count (show Unit events 351 [cell r.cur 72, cell r.cur 147, cell r.cur 193,
      cell r.cur 276] from live.request (bus := 351) (message := [c 72, c 147, c 193, c 276])
      (by decide)) (show Unit events 8 [cell r.cur 276, cell r.cur 79, cell r.cur 267] from
      live.request (bus := 8) (message := [c 276, c 79, c 267]) (by decide)) (bvar_at (C :=
      C) S.store live (start := 267) (index := 292) (by decide) (by decide) (by decide))
  have arguments := (array_snoc (C := C) S.store live (start := 257) (prior := 366) (entry := 82)
      (by decide) (by decide) (by decide) (by decide))
  refine ⟨x, at_, ?_⟩
  rw [← nF] at opened ihs
  have class' : C.gen.cls.getD (cell r.cur 79).val default = M := by
    simp [Cert.gen, List.getD_eq_getElem?_getD, class_]
  rw [minorTy_eq, class', tyD, tyN]
  simp only [opened, walked, ihs, Option.bind_eq_bind, Option.bind_some, motive]
  rw [closed, binders, doms, applied, var, arguments, built, head, fields, indices, spine, name, lvls,
      ds, nPc]
  rfl

end VLean.K.Nested.Generator
