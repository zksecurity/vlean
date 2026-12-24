import Proof.K.Nested.Generator.Prefix

/-! The generated recursor types (bus 365) and rules (buses 368 and 369).
`ruleIhs` is the list of inductive hypotheses which `classGenRule` collects for
the fields below a bound. -/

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

/-- `NpGenRecTy`: the generated recursor type at class `i`. -/
theorem npGenRecTy_of_request (S : Setting key params pvs heights traces events d block first C)
    {i out : F} (sent : Unit events 365 [block, first, i, out]) :
    ConLeche.classGenRecTy C.gen i.val = some (readE C d traces out) := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [rectype]) (by simp [buses]) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [rectype, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl⟩ := msg
  obtain ⟨numParams, _, count, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 65, cell r.cur 98,
      cell r.cur 137, cell r.cur 134, cell r.cur 119, cell r.cur 107, cell r.cur 104, cell r.cur 122,
      cell r.cur 110, cell r.cur 128, cell r.cur 113, cell r.cur 116, cell r.cur 125, cell r.cur 131,
      cell r.cur 140, cell r.cur 146, cell r.cur 101, cell r.cur 143] from live.request (bus := 222)
      (message := [c 65, c 98, c 137, c 134, c 119, c 107, c 104, c 122, c 110, c 128, c 113, c 116,
      c 125, c 131, c 140, c 146, c 101, c 143]) (by decide))
  obtain ⟨pre, _⟩ := S.reads.prefix_ (show Unit events 224 [cell r.cur 65, cell r.cur 98,
      cell r.cur 249, cell r.cur 256] from live.request (bus := 224) (message := [c 65, c 98, c 249,
      c 256]) (by decide))
  have parts := (npMajorAt_of_request S (show Unit events 358 [cell r.cur 65, cell r.cur 98,
      cell r.cur 81, cell r.cur 253, cell r.cur 160, cell r.cur 173] from live.request (bus := 358)
      (message := [c 65, c 98, c 81, c 253, c 160, c 173]) (by decide))).2
  have indices := S.helpers.annotations (show Unit events 175 [9, 0, 0, 0, cell r.cur 91,
      cell r.cur 167, cell r.cur 160, cell r.cur 153] from live.request (bus := 175) (message := [k 9,
      k 0, k 0, k 0, c 91, c 167, c 160, c 153]) (by decide))
  have front := S.helpers.concat (show Unit events 60 [cell r.cur 249, cell r.cur 153,
      cell r.cur 242] from live.request (bus := 60) (message := [c 249, c 153, c 242]) (by decide))
  have applied := S.helpers.apps (show Unit events 61 [cell r.cur 205, cell r.cur 182,
      cell r.cur 72] from live.request (bus := 61) (message := [c 205, c 182, c 72]) (by decide))
  have closed := S.helpers.closeT (show Unit events 172 [cell r.cur 84, 0, 0, cell r.cur 72,
      cell r.cur 233] from live.request (bus := 172) (message := [c 84, k 0, k 0, c 72, c 233])
      (by decide))
  have var := (slotVar_at S.store live (var := 205) (sort := 217) (lv := 226) (nP := 119) (s := 214)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (live.natBound (by decide)) (live.natBound (by decide)) numParams S.levels)
  have motive := motVar_eq S count (show Unit events 351 [cell r.cur 65, cell r.cur 98, cell r.cur 128,
      cell r.cur 198] from live.request (bus := 351) (message := [c 65, c 98, c 128, c 198])
      (by decide)) (show Unit events 8 [cell r.cur 198, cell r.cur 81, cell r.cur 189] from
      live.request (bus := 8) (message := [c 198, c 81, c 189]) (by decide)) (bvar_at (C :=
      C) S.store live (start := 189) (index := 214) (by decide) (by decide) (by decide))
  have binders := (array_snoc (C := C) S.store live (start := 84) (prior := 242) (entry := 173)
      (by decide) (by decide) (by decide) (by decide))
  have arguments := (array_snoc (C := C) S.store live (start := 182) (prior := 160) (entry := 263)
      (by decide) (by decide) (by decide) (by decide))
  obtain ⟨preLength, preBound⟩ := (show (readA C d traces (cell r.cur 249)).length =
      (cell r.cur 253).val ∧ (cell r.cur 253).val < 2 ^ 28 from array_length S.store live (start := 249)
      (by decide))
  obtain ⟨ifsLength, ifsBound⟩ := (show (readA C d traces (cell r.cur 160)).length =
      (cell r.cur 164).val ∧ (cell r.cur 164).val < 2 ^ 28 from array_length S.store live (start := 160)
      (by decide))
  have opened := Tele.fvar_at C.names S.store live (start := 263) (type := 173)
    (index := c 164 +ₑ c 253) (by decide) (by decide) (by decide) (by decide)
  change readE C d traces (cell r.cur 263) =
      .fvar ((cell r.cur 164) + (cell r.cur 253)).val (readE C d traces (cell r.cur 173)) at opened
  rw [val_add ifsBound preBound, ← ifsLength, ← preLength, pre, Nat.add_comm] at opened
  rw [← preLength, pre] at parts
  rw [ConLeche.classGenRecTy, show C.gen.pre = C.pre from rfl]
  simp only [parts, Option.bind_eq_bind, Option.bind_some, motive]
  rw [closed, binders, front, indices, pre, applied, var, arguments, opened]
  rfl

/-! ## Rules -/

/-- The inductive hypothesis of field `i` in a rule, if the field is recursive. -/
def ruleIh (g : ConLeche.ClassGen) (recOf : Nat → Option ConLeche.Name) (us : List ConLeche.Level)
    (x : ConLeche.ClassCtor) (fvs ws pvars : List ConLeche.Expr) (i : Nat) : Option (Option ConLeche.Expr) :=
  match x.kinds.getD i .ordinary with
  | .ordinary => some none
  | .recursive t tele => do
    let f := fvs.getD i default
    let (xs, idx) ← g.ihParts t tele (ws.getD i default) (g.pre.length + x.nF)
    let r ← recOf t
    pure (some (ConLeche.closeLams (xs.map g.binder) (g.pre.length + x.nF)
      (ConLeche.Expr.mkAppN (.const r us) (pvars ++ idx ++ [ConLeche.Expr.mkAppN f xs]))))

def ruleIhs (g : ConLeche.ClassGen) (recOf : Nat → Option ConLeche.Name) (us : List ConLeche.Level)
    (x : ConLeche.ClassCtor) (fvs ws pvars : List ConLeche.Expr) (n : Nat) : Option (List ConLeche.Expr) :=
  (List.range n).filterMapM (ruleIh g recOf us x fvs ws pvars)

/-- The variables of the prefix: the parameters, then the slot variables. -/
def prefixVars (g : ConLeche.ClassGen) : List ConLeche.Expr :=
  (List.range g.pre.length).map fun i => if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)

theorem classGenRule_eq (g : ConLeche.ClassGen) (recOf : Nat → Option ConLeche.Name)
    (us : List ConLeche.Level) (i : Nat) (x : ConLeche.ClassCtor) :
    ConLeche.classGenRule g recOf us i x = (do
      let (s, _) ← (List.range g.slots.length).zip g.slots |>.find? fun (_, slot) =>
        match slot with | .minor i' ctor _ => i' == i && ctor == x.cv.name | _ => false
      let (fvs, _) ← ConLeche.openPisAtFvars x.nF x.tyD g.pre.length
      let ws ← ConLeche.targetPiDomsWith fvs x.tyN
      let ihs ← ruleIhs g recOf us x fvs ws (prefixVars g) x.nF
      pure (ConLeche.closeLams (g.pre ++ fvs.map g.binder) 0
        (ConLeche.Expr.mkAppN (g.slotVar s) (fvs ++ ihs)))) := rfl

theorem prefixVars_eq (params : C.params.length = C.shape.nP)
    (pre : C.pre.length = C.shape.nP + C.read.slots.length) :
    prefixVars C.gen = C.params ++ (List.range C.read.slots.length).map C.gen.slotVar := by
  rw [prefixVars, show C.gen.pre = C.pre from rfl, pre, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.ext_getElem (by simp [params]) fun i h _ => ?_
    have inside : i < C.shape.nP := by simpa using h
    simp [show C.gen.nP = C.shape.nP from rfl, show C.gen.params = C.params from rfl, inside,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (params ▸ inside)]
  · refine List.map_congr_left fun i _ => ?_
    simp [show C.gen.nP = C.shape.nP from rfl]

private theorem filterMapM_snoc {α β : Type} (f : α → Option (Option β)) (l : List α) (a : α)
    {ys : List β} {y : Option β} (prior : l.filterMapM f = some ys) (last : f a = some y) :
    (l ++ [a]).filterMapM f = some (ys ++ y.toList) := by
  induction l generalizing ys with
  | nil =>
    simp at prior
    subst prior
    cases y <;> simp [List.filterMapM_cons, last]
  | cons b l ih =>
    rw [List.cons_append, List.filterMapM_cons]
    rw [List.filterMapM_cons] at prior
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prior ⊢
    obtain ⟨z, hz, prior⟩ := prior
    refine ⟨z, hz, ?_⟩
    cases z with
    | none => exact ih prior
    | some z =>
      simp only [Option.bind_eq_some_iff] at prior ⊢
      obtain ⟨w, hw, prior⟩ := prior
      exact ⟨_, ih hw, by cases prior; rfl⟩

/-- `NpRuleIhs`: the inductive hypotheses of the fields below `n` in a rule of
constructor `j` of class `i`, at the recursors' levels. -/
theorem npRuleIhs_of_request (S : Setting key params pvs heights traces events d block first C)
    {i j us fvs ws pvars n acc : F}
    (sent : Unit events 369 [block, first, i, j, us, fvs, ws, pvars, n, acc])
    {x : ConLeche.ClassCtor} (at_ : C.ctor i.val j.val = some x) :
    ruleIhs C.gen (ConLeche.classRecOf C.read.recCls C.recs) (readU C traces us) x
        (readA C d traces fvs) (readA C d traces ws) (readA C d traces pvars) n.val =
      some (readA C d traces acc) := by
  induction rank : n.val using Nat.strong_induction_on generalizing n acc with
  | ind _ ih =>
    obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [ruleihsNil, ruleihsOrd, ruleihsRec])
      (by simp [buses]) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · simp only [ruleihsNil, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      rw [← rank, (array_nil (C := C) S.store live (start := 27) (by decide) (by decide))]
      rfl
    · simp only [ruleihsOrd, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 54) (by decide))
      have prior := ih _ (by rw [← rank, val_succ small]; omega) (show Unit events 369 [cell r.cur 34,
          cell r.cur 44, cell r.cur 41, cell r.cur 57, cell r.cur 73, cell r.cur 47, cell r.cur 79,
          cell r.cur 66, cell r.cur 54, cell r.cur 27] from live.request (bus := 369) (message := [c 34,
          c 44, c 41, c 57, c 73, c 47, c 79, c 66, c 54, c 27]) (by decide)) rfl
      obtain ⟨x', y, at', kind, code⟩ := S.reads.kind (show Unit events 235 [cell r.cur 34,
          cell r.cur 44, cell r.cur 41, cell r.cur 57, cell r.cur 54, 0, cell r.cur 60,
          cell r.cur 63] from live.request (bus := 235) (message := [c 34, c 44, c 41, c 57, c 54, k 0,
          c 60, c 63]) (by decide))
      obtain rfl : x' = x := Option.some.inj (at'.symm.trans at_)
      obtain rfl := code.1 rfl
      rw [← rank, val_succ small, ruleIhs, List.range_succ]
      refine (filterMapM_snoc _ _ _ prior (y := none) ?_).trans (by simp)
      simp [ruleIh, List.getD_eq_getElem?_getD, kind]
    · simp only [ruleihsRec, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
      have small := (live.natBound (col := 156) (by decide))
      have prior := ih _ (by rw [← rank, val_succ small]; omega) (show Unit events 369 [cell r.cur 79,
          cell r.cur 121, cell r.cur 95, cell r.cur 175, cell r.cur 208, cell r.cur 124, cell r.cur 298,
          cell r.cur 201, cell r.cur 156, cell r.cur 65] from live.request (bus := 369) (message :=
          [c 79, c 121, c 95, c 175, c 208, c 124, c 298, c 201, c 156, c 65]) (by decide)) rfl
      obtain ⟨x', y, at', kind, code⟩ := S.reads.kind (show Unit events 235 [cell r.cur 79,
          cell r.cur 121, cell r.cur 95, cell r.cur 175, cell r.cur 156, 1, cell r.cur 265,
          cell r.cur 268] from live.request (bus := 235) (message := [c 79, c 121, c 95, c 175, c 156,
          k 1, c 265, c 268]) (by decide))
      obtain rfl : x' = x := Option.some.inj (at'.symm.trans at_)
      obtain rfl := code.2 rfl
      obtain ⟨_, x'', _, at'', _, _, nF, _⟩ := S.reads.genCtor (show Unit events 234 [cell r.cur 79,
          cell r.cur 121, cell r.cur 95, cell r.cur 175, cell r.cur 241, cell r.cur 184, cell r.cur 271,
          cell r.cur 280, cell r.cur 238] from live.request (bus := 234) (message := [c 79, c 121, c 95,
          c 175, c 241, c 184, c 271, c 280, c 238]) (by decide))
      obtain rfl : x'' = x' := Option.some.inj (at''.symm.trans at_)
      obtain ⟨pre, _⟩ := S.reads.prefix_ (show Unit events 224 [cell r.cur 79, cell r.cur 121,
          cell r.cur 194, cell r.cur 149] from live.request (bus := 224) (message := [c 79, c 121,
          c 194, c 149]) (by decide))
      have parts := npIhParts_of_request S (show Unit events 360 [cell r.cur 79, cell r.cur 121,
          cell r.cur 265, cell r.cur 268, cell r.cur 289, cell r.cur 184 + cell r.cur 198,
          cell r.cur 312, cell r.cur 159] from live.request (bus := 360) (message := [c 79, c 121,
          c 265, c 268, c 289, c 184 +ₑ c 198, c 312, c 159]) (by decide))
      have recursor := npRecOf_of_request S (show Unit events 367 [cell r.cur 79, cell r.cur 121,
          cell r.cur 265, cell r.cur 214] from live.request (bus := 367) (message := [c 79, c 121,
          c 265, c 214]) (by decide))
      have field := S.helpers.get (show Unit events 8 [cell r.cur 124, cell r.cur 156,
          cell r.cur 112] from live.request (bus := 8) (message := [c 124, c 156, c 112]) (by decide))
      have walked := S.helpers.get (show Unit events 8 [cell r.cur 298, cell r.cur 156,
          cell r.cur 289] from live.request (bus := 8) (message := [c 298, c 156, c 289]) (by decide))
      have doms := S.helpers.annotations (show Unit events 175 [9, 0, 0, 0, cell r.cur 105,
          cell r.cur 178, cell r.cur 312, cell r.cur 305] from live.request (bus := 175) (message :=
          [k 9, k 0, k 0, k 0, c 105, c 178, c 312, c 305]) (by decide))
      have applied := S.helpers.apps (show Unit events 61 [cell r.cur 112, cell r.cur 312,
          cell r.cur 131] from live.request (bus := 61) (message := [c 112, c 312, c 131]) (by decide))
      have front := S.helpers.concat (show Unit events 60 [cell r.cur 201, cell r.cur 159,
          cell r.cur 187] from live.request (bus := 60) (message := [c 201, c 159, c 187]) (by decide))
      have body := S.helpers.apps (show Unit events 61 [cell r.cur 140, cell r.cur 98,
          cell r.cur 86] from live.request (bus := 61) (message := [c 140, c 98, c 86]) (by decide))
      have closed := S.helpers.closeL (show Unit events 173 [cell r.cur 305, 0,
          cell r.cur 184 + cell r.cur 198, cell r.cur 86, cell r.cur 166] from live.request (bus := 173)
          (message := [c 305, k 0, c 184 +ₑ c 198, c 86, c 166]) (by decide))
      have head := (const_at (C := C) S.store live (start := 140) (slot := 214) (us := 208) (by decide)
          (by decide) (by decide) (by decide))
      have arguments := (array_snoc (C := C) S.store live (start := 98) (prior := 187) (entry := 131)
          (by decide) (by decide) (by decide) (by decide))
      have result := (array_snoc (C := C) S.store live (start := 72) (prior := 65) (entry := 166)
          (by decide) (by decide) (by decide) (by decide))
      obtain ⟨length, bound⟩ := (show (readA C d traces (cell r.cur 194)).length =
          (cell r.cur 198).val ∧ (cell r.cur 198).val < 2 ^ 28 from array_length S.store live (start :=
          194) (by decide))
      have depth : ((cell r.cur 184) + (cell r.cur 198)).val = C.gen.pre.length + x''.nF := by
        rw [val_add (live.natBound (col := 184) (by decide)) bound, ← length, pre, nF, Nat.add_comm]
        rfl
      rw [depth] at parts closed
      rw [← rank, val_succ small, ruleIhs, List.range_succ, result]
      refine filterMapM_snoc _ _ _ prior (y := some _) ?_
      simp only [ruleIh, List.getD_eq_getElem?_getD, kind, walked, field, Option.getD_some, parts,
        recursor, Option.bind_eq_bind, Option.bind_some]
      rw [closed, doms, body, head, arguments, front, applied]
      rfl

/-- The first slot of a constructor's minor premise. -/
private theorem first_minor {i : Nat} {ctor : ConLeche.Name} {n : Nat} {ihs : List (Nat × Nat)}
    {slots : List ConLeche.ClassSlot} (none_ : minorHits slots i ctor n = [])
    (at_ : slots[n]? = some (.minor i ctor ihs)) :
    ((List.range slots.length).zip slots).find? (fun (_, slot) =>
      match slot with | .minor i' ctor' _ => i' == i && ctor' == ctor | _ => false) =
        some (n, .minor i ctor ihs) := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, n, by simpa using inside, by simp [value], fun j below => ?_⟩
  have miss := List.filterMap_eq_nil_iff.mp none_ j (List.mem_range.mpr below)
  have there : j < slots.length := below.trans inside
  simp only [minorHit, List.getElem?_eq_getElem there] at miss
  simp only [List.getElem_zip]
  rcases h : slots[j] with _ | ⟨i', ctor', ihs'⟩
  · rfl
  · rw [h] at miss
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at miss
    simpa [Decidable.imp_iff_not_or] using miss

/-- `NpGenRule`: the generated rule of constructor `j` of class `i`. -/
theorem npGenRule_of_request (S : Setting key params pvs heights traces events d block first C)
    {i j us out : F} (sent : Unit events 368 [block, first, i, j, us, out]) :
    ∃ x, C.ctor i.val j.val = some x ∧
      ConLeche.classGenRule C.gen (ConLeche.classRecOf C.read.recCls C.recs) (readU C traces us)
        i.val x = some (readE C d traces out) := by
  obtain ⟨m, among, r, live, msg⟩ := S.provider sent (rows := [rule]) (by simp [buses]) (by decide)
  obtain rfl := List.mem_singleton.mp among
  simp only [rule, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := msg
  obtain ⟨_, x, _, at_, _, name, nF, _, tyD, tyN⟩ := S.reads.genCtor
      (show Unit events 234 [cell r.cur 79, cell r.cur 126, cell r.cur 95, cell r.cur 212,
      cell r.cur 286, cell r.cur 227, cell r.cur 328, cell r.cur 337, cell r.cur 283] from
      live.request (bus := 234) (message := [c 79, c 126, c 95, c 212, c 286, c 227, c 328, c 337,
      c 283]) (by decide))
  obtain ⟨numParams, _⟩ := S.reads.header (show Unit events 222 [cell r.cur 79, cell r.cur 126,
      cell r.cur 172, cell r.cur 169, cell r.cur 154, cell r.cur 142, cell r.cur 139, cell r.cur 157,
      cell r.cur 145, cell r.cur 163, cell r.cur 148, cell r.cur 151, cell r.cur 160, cell r.cur 166,
      cell r.cur 175, cell r.cur 181, cell r.cur 136, cell r.cur 178] from live.request (bus := 222)
      (message := [c 79, c 126, c 172, c 169, c 154, c 142, c 139, c 157, c 145, c 163, c 148, c 151,
      c 160, c 166, c 175, c 181, c 136, c 178]) (by decide))
  obtain ⟨pre, size, params, pvars⟩ := S.reads.prefix_ (show Unit events 224 [cell r.cur 79,
      cell r.cur 126, cell r.cur 251, cell r.cur 258] from live.request (bus := 224) (message := [c 79,
      c 126, c 251, c 258]) (by decide))
  obtain ⟨none_, _⟩ := npMinorScan_of_request S (show Unit events 352 [cell r.cur 79, cell r.cur 126,
      cell r.cur 95, cell r.cur 286, cell r.cur 280, 0, 0] from live.request (bus := 352) (message :=
      [c 79, c 126, c 95, c 286, c 280, k 0, k 0]) (by decide))
  obtain ⟨ihs, slot, _⟩ := S.reads.minor (show Unit events 230 [cell r.cur 79, cell r.cur 126,
      cell r.cur 280, 0, cell r.cur 188, cell r.cur 221, cell r.cur 105, cell r.cur 95, cell r.cur 286,
      cell r.cur 230] from live.request (bus := 230) (message := [c 79, c 126, c 280, k 0, c 188, c 221,
      c 105, c 95, c 286, c 230]) (by decide))
  have found := first_minor (List.length_eq_zero_iff.mp none_) slot
  have opened := S.helpers.opens (show Unit events 202 [cell r.cur 328, cell r.cur 227, cell r.cur 255,
      cell r.cur 129, cell r.cur 233] from live.request (bus := 202) (message := [c 328, c 227, c 255,
      c 129, c 233]) (by decide))
  have walked := S.helpers.piDoms (show Unit events 204 [cell r.cur 129, cell r.cur 337, cell r.cur 346,
      cell r.cur 265] from live.request (bus := 204) (message := [c 129, c 337, c 346, c 265])
      (by decide))
  have hypotheses := npRuleIhs_of_request S (show Unit events 369 [cell r.cur 79, cell r.cur 126,
      cell r.cur 95, cell r.cur 212, cell r.cur 274, cell r.cur 129, cell r.cur 346, cell r.cur 258,
      cell r.cur 227, cell r.cur 65] from live.request (bus := 369) (message := [c 79, c 126, c 95,
      c 212, c 274, c 129, c 346, c 258, c 227, c 65]) (by decide)) at_
  have doms := S.helpers.annotations (show Unit events 175 [9, 0, 0, 0, cell r.cur 112, cell r.cur 215,
      cell r.cur 129, cell r.cur 119] from live.request (bus := 175) (message := [k 9, k 0, k 0, k 0,
      c 112, c 215, c 129, c 119]) (by decide))
  have binders := S.helpers.concat (show Unit events 60 [cell r.cur 251, cell r.cur 119,
      cell r.cur 98] from live.request (bus := 60) (message := [c 251, c 119, c 98]) (by decide))
  have arguments := S.helpers.concat (show Unit events 60 [cell r.cur 129, cell r.cur 65,
      cell r.cur 72] from live.request (bus := 60) (message := [c 129, c 65, c 72]) (by decide))
  have applied := S.helpers.apps (show Unit events 61 [cell r.cur 310, cell r.cur 72,
      cell r.cur 86] from live.request (bus := 61) (message := [c 310, c 72, c 86]) (by decide))
  have closed := S.helpers.closeL (show Unit events 173 [cell r.cur 98, 0, 0, cell r.cur 86,
      cell r.cur 242] from live.request (bus := 173) (message := [c 98, k 0, k 0, c 86, c 242])
      (by decide))
  have var := (slotVar_at S.store live (var := 310) (sort := 319) (lv := 353) (nP := 154) (s := 280)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (live.natBound (by decide)) (live.natBound (by decide)) numParams S.levels)
  refine ⟨x, at_, ?_⟩
  rw [← ((show (readA C d traces (cell r.cur 251)).length = (cell r.cur 255).val ∧
      (cell r.cur 255).val < 2 ^ 28 from array_length S.store live (start := 251) (by decide))).1, pre,
      ← nF] at opened
  rw [← nF, pvars, ← prefixVars_eq params size] at hypotheses
  rw [classGenRule_eq, name, tyD, tyN, show C.gen.slots = C.read.slots from rfl,
    show C.gen.pre = C.pre from rfl]
  simp only [found, opened, walked, hypotheses, Option.bind_eq_bind, Option.bind_some]
  rw [closed, binders, doms, pre, applied, var, arguments]
  rfl

end VLean.K.Nested.Generator
