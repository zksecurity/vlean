import Proof.K.Nested.Walk.Meaning

/-! NpWalkField: every checked request is a field of con-leche's positivity
walk, when the requests at smaller heights are. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
open Swirl Expressions CoreSoundness
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (Member Split on eq need natural)
open Infer (Bundle Unit readE readA)
open Select (name readL)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {m : Member} {r : Frame} {block first : F} {ctx : ConLeche.NestCtx}
  {table : ConLeche.Name → ConLeche.ConstantVal × Nat} {P : ConLeche.NestCtorNf → Prop}

local notation "v" => cell r.cur

/-- A bus 257 request at bundle 1. -/
theorem Outside.head (out : Outside events d traces block first B ctx table P) {h e w : F}
    (sent : Unit events 257 [block, first, 1, 0, h, e, w]) :
    HeadNormalAt B.stage B.params (readE B d traces e) (readE B d traces w) :=
  out.infer.head (h := h) (by
    rw [show Infer.stageCode 1 = 1 by decide, show Infer.psCode 1 = 0 by decide]
    exact sent)

/-- The code of a container field, from the zero test of its binder depth. -/
theorem kind_nested {kb zero : F} (test : zero = if kb = 0 then 1 else 0) :
    kindOf (5 + zero * (-1) : F).val = .nested (kb.val != 0) := by
  subst test
  by_cases h : kb = 0
  · subst h
    decide
  · have ne : kb.val ≠ 0 := fun same => h (Fin.ext same)
    simp only [h]
    have hit : (kb.val != 0) = true := by simpa using ne
    rw [hit]
    decide

theorem stack_flat {prog : List ConLeche.NestHole} {xs : List ConLeche.Expr}
    (h : 1 = Occur.bit ((xs.drop (0 : F).val).all fun x => decide (x.fvarB ≤ ctx.hiAt 0))) :
    ConLeche.nestWalkStack ctx prog xs = [] :=
  ite_eq_left (bit_true h)

theorem stack_keep {prog : List ConLeche.NestHole} {xs : List ConLeche.Expr}
    (h : 0 = Occur.bit ((xs.drop (0 : F).val).all fun x => decide (x.fvarB ≤ ctx.hiAt 0))) :
    ConLeche.nestWalkStack ctx prog xs = prog :=
  ite_eq_right (fun hit => Bool.noConfusion ((bit_false h).symm.trans hit))

/-- A container field, from the requests of one of its rows. -/
theorem cont_of_requests
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (walks : WalkChecks key) (look : Lookups events d traces B)
    (out : Outside events d traces block first B ctx table P)
    {n m act pK pH pB kb e w hh head args cs np names hi nPc idx ds nI cty keyt gN gT g0 us i : F}
    {dep : Nat} {kind : ConLeche.NestFieldKind}
    (scope : Scope B d traces ctx np names)
    (high : hi.val = ctx.hiAt (readProg B d traces pK pH pB).length)
    (literal : (readE B d traces e).getAppFn = .const (name d i) (readL B traces us) ∨
      (readAct B d traces act = [] ∧ ∃ ty val, readE B d traces e = .letE ty val (.bvar 0) ∧
        val.getAppFn = .const (name d i) (readL B traces us)))
    (normal : Unit events 257 [block, first, 1, 0, hh, e, w])
    (occurs : Unit events 181 [w, names, np, hi, 1])
    (spine : Unit events 15 [w, head, args])
    (headed : readE B d traces head = .const (name d i) (readL B traces us))
    (outside : Unit events 46 [i, names, 0])
    (container : Unit events 286 [block, first, i, nPc, cs])
    (length : (readA B d traces args).length = nPc.val + nI.val)
    (indices : Unit events 198 [args, nPc, idx])
    (free : Unit events 182 [idx, names, np, hi, 0, 0])
    (firsts : Unit events 197 [args, nPc, ds])
    (closed : Unit events 196 [ds, hi, 0]) (wscoped : Unit events 189 [ds, hi, 0])
    (keys : Unit events 275 [block, first, pK, hi, 0])
    (inst : Unit events 281 [block, first, hi, i, us, ds, nI, cty])
    (term : Unit events 61 [head, ds, keyt]) (new : Unit events 274 [block, first, act, keyt, 0])
    (group : Unit events 8 [gN, 0, g0])
    (named : Replace.entryName B.names (readExpr (Arrays.withLevels d traces) traces g0) = name d i)
    (coded : kind = .nested (kb.val != 0)) (less : m.val < n.val)
    (frame : WalkAt B.source B.stage B.params B.view P ctx m.val
      (.frame (readAct B d traces act)
        (ConLeche.nestWalkStack ctx (readProg B d traces pK pH pB) (readA B d traces ds))
        (readL B traces us) (readA B d traces ds) (readGroup B d traces gN gT))) :
    WalkAt B.source B.stage B.params B.view P ctx n.val
      (.field (readAct B d traces act) (readProg B d traces pK pH pB) dep kb.val
        (readE B d traces e) kind (readE B d traces w)) := by
  obtain ⟨fn, argv⟩ := look.spine spine
  have front := look.take firsts
  have back := look.drop indices
  have zero : (0 : F).val = 0 := rfl
  rw [← argv] at front back length
  have occ := bit_true (scope.occ look high occurs)
  have none := scope.occ_none look high free
  have bounds := look.scopeA closed
  have wf := look.wscA wscoped
  have prog := npProgScoped_of_request store walks.progScoped look keys
  have lit := npInstLit_of_request store walks.instLit walks.instBind look out inst
  have apart := npNotIn_of_request store walks.notIn look new
  have applied := look.apps term
  have contained := out.container container
  have first' := look.getName group
  rw [named, zero] at first'
  rw [zero, List.drop_zero] at prog apart
  rw [high] at bounds wf prog lit
  rw [headed] at applied
  have absent := bit_false (look.member outside)
  rw [scope.names] at absent
  subst coded
  rw [front] at frame bounds wf lit applied
  rw [back] at none
  refine .cont literal (out.head normal) occ (fn.trans headed) absent contained length
    (name_ne_quot _ _) none bounds wf (scoped_of_keys prog) lit ?_ ?_ less frame
  · intro mem
    obtain ⟨x, among, same⟩ := List.mem_map.mp mem
    exact apart x among (applied.trans (term_of_key (name_ne_anonymous _ _) same).symm)
  · have some' := frame_ne frame
    revert first' some'
    rw [readGroup]
    cases readNames B d traces gN with
    | nil => intro h; cases h
    | cons a as =>
      cases readA B d traces gT with
      | nil => intro _ h; exact absurd rfl h
      | cons b bs => intro h _; cases h; rfl

/-- Every NpWalkField request is a field of the positivity walk, given the
requests at smaller heights. -/
theorem npWalkField_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkField key = true) (walks : WalkChecks key) (look : Lookups events d traces B)
    (out : Outside events d traces block first B ctx table P)
    {h n act pK pH pB dep kb e code nf : F}
    (sent : Unit events 270 [block, first, h, n, act, pK, pH, pB, dep, kb, e, code, nf])
    (below : Below events d traces block first B ctx table P h) :
    FieldMeaning B d traces ctx P n act pK pH pB dep kb e code nf := by
  intro stack
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 270 ≠ 2) sent
  simp only [fieldMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · have scope := out.scope (live.request (bus := 222) (message := [c 96, c 115, c 205, c 188, c
      253, c 154, c 151, c 176, c 167, c 182, c 170, c 173, c 179, c 185, c 214, c 233, c 148, c
      224]) (by decide)) (live.request (bus := 223) (message := [c 96, c 115, c 191, c 135, c 240, c
      198, c 121, c 142, c 227, c 208, c 128, c 256, c 217, c 157]) (by decide))
    obtain ⟨high, _⟩ := scope.frames stack store live
    have fuel := pred_index (live.bound (s := ⟨c 0, k (-1) +ₑ c 250, 302, 303⟩) (by decide)
        live.live)
    have normal := out.norm (live.request (bus := 260) (message := [c 96, c 115, k 1, c 164, c 106,
        c 293]) (by decide))
    have free := bit_false (scope.occ look high (live.request (bus := 181) (message := [c 293, c
        256, c 253, (c 253 +ₑ c 260) +ₑ c 290, k 0]) (by decide)))
    have occ := scope.occ look high (live.request (bus := 181) (message := [c 106, c 256, c 253, (c
        253 +ₑ c 260) +ₑ c 290, c 93]) (by decide))
    have choice : cell r.cur 93 * (cell r.cur 106 * -1 + cell r.cur 293) - cell r.cur 304 = 0 :=
      live.poly (e := .sub (.mul (c 93) (.add (.mul (c 106) (k (-1))) (c 293))) (c 304)) (by decide)
    have value := (show cell r.cur 263 = cell r.cur 106 + cell r.cur 304 from live.column (rhs := c
        106 +ₑ c 304) (by decide))
    simp only [total] at fuel occ
    rw [fuel]
    have made := WalkAt.const (source := B.source) (P := P) (act := readAct B d traces (cell r.cur
        86)) (dep := (cell r.cur 103).val)
      (kb := (cell r.cur 247).val) (n := (-1 + cell r.cur 250 : F).val) normal free
    have same : readE B d traces (cell r.cur 263) =
        if (readE B d traces (cell r.cur 106)).nestOcc ctx.names ctx.nP
          (ctx.hiAt (readProg B d traces (cell r.cur 286) (cell r.cur 279) (cell r.cur 272)).length)
              then
          readE B d traces (cell r.cur 293) else readE B d traces (cell r.cur 106) := by
      split
      next hit =>
        rw [hit] at occ
        have one : cell r.cur 93 = 1 := occ
        rw [one] at choice
        rw [show cell r.cur 263 = cell r.cur 293 by grind]
      next miss =>
        rw [Bool.not_eq_true] at miss
        rw [miss] at occ
        have one : cell r.cur 93 = 0 := occ
        rw [one] at choice
        rw [show cell r.cur 263 = cell r.cur 106 by grind]
    rw [same]
    exact made
  · have scope := out.scope (live.request (bus := 222) (message := [c 129, c 151, c 253, c 236, c
      304, c 205, c 202, c 224, c 215, c 230, c 218, c 221, c 227, c 233, c 262, c 281, c 199, c
      272]) (by decide)) (live.request (bus := 223) (message := [c 129, c 151, c 239, c 186, c 288,
      c 246, c 169, c 193, c 275, c 256, c 176, c 307, c 265, c 208]) (by decide))
    obtain ⟨high, _⟩ := scope.frames stack store live
    have smaller := lt_gap (live.natBound (col := 298) (by decide)) (by
      have gap := live.bound (s := ⟨c 1, (k (-1) +ₑ c 298 *ₑ k (-1)) +ₑ c 301, 353, 354⟩) (by
          decide) live.live
      simp only [total] at gap
      rwa [show (-1 + cell r.cur 301 + cell r.cur 298 * (-1) : F) = -1 + cell r.cur 298 * (-1) +
          cell r.cur 301 by grind])
    have lower : (cell r.cur 166).val < (cell r.cur 163).val :=
      Infer.below_at live (lo := 355) (by decide) (by decide) (by decide)
    have literal := pi_at B store live 142 86 111
    have result := pi_at B store live 323 86 95
    have var := fvar_at B store live 154 (c 139) 86
    have normal := out.head (live.request (bus := 257) (message := [c 129, c 151, k 1, k 0, c 183, c
        142, c 142]) (by decide))
    have occ := bit_true (scope.occ look high (live.request (bus := 181) (message := [c 142, c 307,
        c 304, (c 304 +ₑ c 311) +ₑ c 350, k 1]) (by decide)))
    have free := bit_false (scope.occ look high (live.request (bus := 181) (message := [c 86, c 307,
        c 304, (c 304 +ₑ c 311) +ₑ c 350, k 0]) (by decide)))
    have opened := look.inst (live.request (bus := 165) (message := [c 111, c 154, k 0, c 120]) (by
        decide))
    have closed := look.abs (live.request (bus := 170) (message := [c 314, c 139, k 0, c 95]) (by
        decide))
    have body := below.field lower (live.request (bus := 270) (message := [c 129, c 151, c 166, c
        298, c 104, c 346, c 339, c 332, k 1 +ₑ c 139, k 1 +ₑ c 295, c 120, c 136, c 314]) (by
        decide)) stack
    have dep' := (Select.next_index (live.natBound (col := 139) (by decide))).1
    have kb' := (Select.next_index (live.natBound (col := 295) (by decide))).1
    simp only [total] at var body closed opened normal occ free
    rw [dep', kb', opened, var] at body
    rw [result, closed]
    rw [literal] at normal occ
    exact .pi literal (literal ▸ normal) occ free smaller body
  · have scope := out.scope (live.request (bus := 222) (message := [c 100, c 119, c 218, c 201, c
      317, c 170, c 167, c 189, c 180, c 195, c 183, c 186, c 192, c 198, c 227, c 246, c 164, c
      237]) (by decide)) (live.request (bus := 223) (message := [c 100, c 119, c 204, c 151, c 253,
      c 211, c 125, c 158, c 240, c 221, c 141, c 320, c 230, c 173]) (by decide))
    obtain ⟨high, _⟩ := scope.frames stack store live
    obtain ⟨zero, base⟩ := scope.zero store live
    have fuel := pred_index (live.bound (s := ⟨c 2, k (-1) +ₑ c 314, 366, 367⟩) (by decide)
        live.live)
    have above := live.bound (s := ⟨c 2, c 260 +ₑ c 317 *ₑ k (-1), 368, 369⟩) (by decide) live.live
    have under := live.bound (s := ⟨c 2, ((k (-1) +ₑ c 260 *ₑ k (-1)) +ₑ c 317) +ₑ c 324, 370, 371⟩)
        (by decide) live.live
    have short := live.bound (s := ⟨c 2, (k 33554431 +ₑ c 260 *ₑ k (-1)) +ₑ c 317, 372, 373⟩) (by
        decide) live.live
    have test : cell r.cur 374 = if cell r.cur 263 = 0 then 1 else 0 :=
      live.test (value := c 263) (bit := 374) (inverse := 375) (by decide)
    have member := out.members (live.request (bus := 226) (message := [c 100, c 119, c 260 +ₑ c 317
        *ₑ k (-1), c 272, c 269, c 266, c 296, c 305]) (by decide))
    have normal := out.head (live.request (bus := 257) (message := [c 100, c 119, k 1, k 0, c 148, c
        110, c 357]) (by decide))
    have occ := bit_true (scope.occ look high (live.request (bus := 181) (message := [c 357, c 320,
        c 317, (c 317 +ₑ c 324) +ₑ c 345, k 1]) (by decide)))
    have none := scope.occ_none look high (live.request (bus := 182) (message := [c 93, c 320, c
        317, (c 317 +ₑ c 324) +ₑ c 345, k 0, k 0]) (by decide))
    obtain ⟨fn, argv⟩ := look.spine (live.request (bus := 15) (message := [c 357, c 132, c 93]) (by
        decide))
    have head := fvar_at B store live 132 (c 260) 348
    have length := (length_at B store live 93).1
    have np := live.natBound (col := 317) (by decide)
    have index := live.natBound (col := 260) (by decide)
    simp only [total] at fuel above under short member argv
    have index' : cell r.cur 260 = (cell r.cur 260 + cell r.cur 317 * (-1)) + cell r.cur 317 := by
        grind
    have count := congrArg Fin.val index'
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)] at count
    have most : (cell r.cur 260 + cell r.cur 317 * (-1) : F).val ≤ (33554431 : F).val :=
      le28 above short (by grind)
    have below' : (cell r.cur 260).val < (cell r.cur 317 + cell r.cur 324).val := lt_gap index (by
      rwa [show (-1 + (cell r.cur 317 + cell r.cur 324) + cell r.cur 260 * (-1) : F) =
        -1 + cell r.cur 260 * (-1) + cell r.cur 317 + cell r.cur 324 by grind])
    rw [zero] at below'
    have np' : (cell r.cur 317).val = ctx.nP := scope.np
    have number : (cell r.cur 260).val - ctx.nP = (cell r.cur 260 + cell r.cur 317 * (-1) : F).val
        := by omega
    have kind : kindOf (2 + cell r.cur 260 * 8 + cell r.cur 317 * (-8) + cell r.cur 374 * (-1) :
        F).val =
        if (cell r.cur 263).val = 0 then .recursive ((cell r.cur 260).val - ctx.nP)
        else .reflexive ((cell r.cur 260).val - ctx.nP) := by
      have most' : (cell r.cur 260 + cell r.cur 317 * (-1) : F).val < 2 ^ 25 := by
        have : (33554431 : F).val = 33554431 := rfl
        omega
      rw [number]
      by_cases none' : cell r.cur 263 = 0
      · rw [ite_eq_left none'] at test
        rw [test, ite_eq_left (show (cell r.cur 263).val = 0 from congrArg Fin.val none'),
          show (2 + cell r.cur 260 * 8 + cell r.cur 317 * (-8) + 1 * (-1) : F) =
            1 + (cell r.cur 260 + cell r.cur 317 * (-1)) * 8 by grind, kind_code (by decide) most']
        exact kind_recursive _
      · rw [ite_eq_right none'] at test
        rw [test, ite_eq_right (show ¬ (cell r.cur 263).val = 0 from fun same => none' (Fin.ext
            same)),
          show (2 + cell r.cur 260 * 8 + cell r.cur 317 * (-8) + 0 * (-1) : F) =
            2 + (cell r.cur 260 + cell r.cur 317 * (-1)) * 8 by grind, kind_code (by decide) most']
        exact kind_reflexive _
    rw [fuel, kind]
    refine .hole normal occ (fn.trans head) (by omega)
      (by omega) ?_ ?_
    · rw [argv, length, (show cell r.cur 97 = cell r.cur 269 from live.column (rhs := c 269) (by
        decide)), number, List.getD_eq_getElem?_getD, member]
      rfl
    · rw [argv]
      exact none
  · have scope := out.scope (live.request (bus := 222) (message := [c 100, c 119, c 221, c 204, c
      290, c 173, c 170, c 192, c 183, c 198, c 186, c 189, c 195, c 201, c 230, c 249, c 167, c
      240]) (by decide)) (live.request (bus := 223) (message := [c 100, c 119, c 207, c 151, c 256,
      c 214, c 125, c 158, c 243, c 224, c 141, c 293, c 233, c 176]) (by decide))
    obtain ⟨high, _⟩ := scope.frames stack store live
    obtain ⟨zero, base⟩ := scope.zero store live
    have fuel := pred_index (live.bound (s := ⟨c 3, k (-1) +ₑ c 287, 358, 359⟩) (by decide)
        live.live)
    have above := live.bound (s := ⟨c 3, (c 281 +ₑ c 290 *ₑ k (-1)) +ₑ c 297 *ₑ k (-1), 360, 361⟩)
        (by decide) live.live
    have under := live.bound (s := ⟨c 3, (((k (-1) +ₑ c 281 *ₑ k (-1)) +ₑ c 290) +ₑ c 297) +ₑ c 318,
        362, 363⟩) (by decide) live.live
    have normal := out.head (live.request (bus := 257) (message := [c 100, c 119, k 1, k 0, c 148, c
        110, c 349]) (by decide))
    have occ := bit_true (scope.occ look high (live.request (bus := 181) (message := [c 349, c 293,
        c 290, (c 290 +ₑ c 297) +ₑ c 318, k 1]) (by decide)))
    have none := scope.occ_none look high (live.request (bus := 182) (message := [c 93, c 293, c
        290, (c 290 +ₑ c 297) +ₑ c 318, k 0, k 0]) (by decide))
    obtain ⟨fn, argv⟩ := look.spine (live.request (bus := 15) (message := [c 349, c 132, c 93]) (by
        decide))
    have head := fvar_at B store live 132 (c 281) 340
    have var := fvar_at B store live 272 (c 164) 263
    have length := (length_at B store live 93).1
    have index := live.natBound (col := 281) (by decide)
    have entry := look.get (live.request (bus := 8) (message := [c 307, (c 281 +ₑ c 290 *ₑ k (-1))
        +ₑ c 297 *ₑ k (-1), c 272]) (by decide))
    obtain ⟨shape, number⟩ := look.piAll (live.request (bus := 201) (message := [c 263, c 328, c
        321, c 331]) (by decide))
    simp only [total] at fuel above under entry shape number argv
    have index' : cell r.cur 281 = (cell r.cur 281 + cell r.cur 290 * (-1) + cell r.cur 297 * (-1))
        + (cell r.cur 290 + cell r.cur 297) := by
      grind
    have count := congrArg Fin.val index'
    rw [Fin.val_add, zero, Nat.mod_eq_of_lt (by omega)] at count
    have floor : ctx.hiAt 0 ≤ (cell r.cur 281).val := by rw [count]; exact Nat.le_add_left _ _
    have place : (cell r.cur 281).val - ctx.hiAt 0 = (cell r.cur 281 + cell r.cur 290 * (-1) + cell
        r.cur 297 * (-1) : F).val :=
      Nat.sub_eq_of_eq_add count
    have below' : (cell r.cur 281).val < (cell r.cur 290 + cell r.cur 297 + cell r.cur 318).val :=
        lt_gap index (by
      rwa [show (-1 + (cell r.cur 290 + cell r.cur 297 + cell r.cur 318) + cell r.cur 281 * (-1) :
          F) =
        -1 + cell r.cur 281 * (-1) + cell r.cur 290 + cell r.cur 297 + cell r.cur 318 by grind])
    rw [high] at below'
    obtain ⟨kt, base', hit⟩ := holesOf_hit stack.holes stack.bases entry
    rw [fuel, show kindOf (3 : F).val = .inProgress by decide]
    refine .frameHole normal occ (fn.trans head) floor below' ?_ ?_ ?_
      (h := holeOf kt (readE B d traces (cell r.cur 272)) base')
    · rw [readProg, List.reverse_reverse]
      change (holesOf _ _ _)[(cell r.cur 281).val - ctx.hiAt 0]? = _
      rw [place]
      exact hit
    · rw [argv]
      exact none
    · rw [argv, length, (show cell r.cur 97 = cell r.cur 328 from live.column (rhs := c 328) (by
        decide)), var, holeOf, ConLeche.Expr.fvarTypeD, shape]
      exact number
  · have scope := out.scope (live.request (bus := 222) (message := [c 100, c 166, c 300, c 283, c
      370, c 252, c 249, c 271, c 262, c 277, c 265, c 268, c 274, c 280, c 309, c 328, c 246, c
      319]) (by decide)) (live.request (bus := 223) (message := [c 100, c 166, c 286, c 233, c 335,
      c 293, c 198, c 240, c 322, c 303, c 223, c 376, c 312, c 255]) (by decide))
    obtain ⟨high, _⟩ := scope.frames stack store live
    obtain ⟨zero, base⟩ := scope.zero store live
    have smaller := lt_gap (live.natBound (col := 361) (by decide)) (by
      have gap := live.bound (s := ⟨c 4, (k (-1) +ₑ c 361 *ₑ k (-1)) +ₑ c 364, 433, 434⟩) (by
          decide) live.live
      simp only [total] at gap
      rwa [show (-1 + cell r.cur 364 + cell r.cur 361 * (-1) : F) = -1 + cell r.cur 361 * (-1) +
          cell r.cur 364 by grind])
    have lower : (cell r.cur 195).val < (cell r.cur 192).val :=
      Infer.below_at live (lo := 435) (by decide) (by decide) (by decide)
    have source : readE B d traces (cell r.cur 205) = .const (name d (cell r.cur 107)) (readL B
        traces (cell r.cur 411)) := by
      rw [(const_at B store live 205 107).1, (show cell r.cur 208 = cell r.cur 411 from live.column
          (rhs := c 411) (by decide))]
    have head : readE B d traces (cell r.cur 214) = .const (name d (cell r.cur 107)) (readL B traces
        (cell r.cur 411)) := by
      rw [(const_at B store live 214 107).1, (show cell r.cur 217 = cell r.cur 411 from live.column
          (rhs := c 411) (by decide))]
    have first' := (const_at B store live 169 107).2
    have test : cell r.cur 437 = if cell r.cur 349 = 0 then 1 else 0 :=
      live.test (value := c 349) (bit := 437) (inverse := 438) (by decide)
    have length := (length_at B store live 93).1
    have small := live.natBound (col := 367) (by decide)
    have small' := live.natBound (col := 373) (by decide)
    rw [(show cell r.cur 97 = cell r.cur 367 + cell r.cur 373 from live.column (rhs := c 367 +ₑ c
        373) (by decide))] at length
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm] at length
    have literal := Or.inl (b := readAct B d traces (cell r.cur 86) = [] ∧ ∃ ty val, readE B d
        traces (cell r.cur 157) = .letE ty val (.bvar 0) ∧ val.getAppFn = .const (name d (cell r.cur
        107)) (readL B traces (cell r.cur 411))) ((look.spine (live.request (bus := 15) (message :=
        [c 157, c 205, c 426]) (by decide))).1.trans source)
    have spread := npFvbAll_of_request store walks.fvbAll look (live.request (bus := 305) (message
        := [c 150, c 370 +ₑ c 380, k 0, k 1]) (by decide))
    simp only [total, zero] at spread
    have frame := below.frame lower (live.request (bus := 273) (message := [c 100, c 166, c 195, c
        361, c 86, c 383, c 383, c 383, c 411, c 150, c 178, c 185]) (by decide)) (nil_stack (nil_at
        B store live 383).1).1
    simp only [total] at frame
    rw [(nil_stack (nil_at B store live 383).1).2, ← show ConLeche.nestWalkStack ctx (readProg B d
        traces (cell r.cur 404) (cell r.cur 397) (cell r.cur 390)) (readA B d traces (cell r.cur
        150)) = [] from stack_flat spread] at frame
    exact cont_of_requests store walks look out scope high literal (live.request (bus := 257)
        (message := [c 100, c 166, k 1, k 0, c 230, c 157, c 417]) (by decide)) (live.request (bus
        := 181) (message := [c 417, c 376, c 370, (c 370 +ₑ c 380) +ₑ c 408, k 1]) (by decide))
      (live.request (bus := 15) (message := [c 417, c 214, c 93]) (by decide)) head (live.request
          (bus := 46) (message := [c 107, c 376, k 0]) (by decide)) (live.request (bus := 286)
          (message := [c 100, c 166, c 107, c 373, c 131]) (by decide)) length (live.request (bus :=
          198) (message := [c 93, c 373, c 342]) (by decide)) (live.request (bus := 182) (message :=
          [c 342, c 376, c 370, (c 370 +ₑ c 380) +ₑ c 408, k 0, k 0]) (by decide)) (live.request
          (bus := 197) (message := [c 93, c 373, c 150]) (by decide)) (live.request (bus := 196)
          (message := [c 150, (c 370 +ₑ c 380) +ₑ c 408, k 0]) (by decide))
      (live.request (bus := 189) (message := [c 150, (c 370 +ₑ c 380) +ₑ c 408, k 0]) (by decide))
          (live.request (bus := 275) (message := [c 100, c 166, c 404, (c 370 +ₑ c 380) +ₑ c 408, k
          0]) (by decide)) (live.request (bus := 281) (message := [c 100, c 166, (c 370 +ₑ c 380) +ₑ
          c 408, c 107, c 411, c 150, c 367, c 138]) (by decide)) (live.request (bus := 61) (message
          := [c 214, c 150, c 352]) (by decide)) (live.request (bus := 274) (message := [c 100, c
          166, c 86, c 352, k 0]) (by decide)) (live.request (bus := 8) (message := [c 178, k 0, c
          169]) (by decide)) first' (kind_nested test) smaller
      frame
  · have scope := out.scope (live.request (bus := 222) (message := [c 100, c 166, c 300, c 283, c
      370, c 252, c 249, c 271, c 262, c 277, c 265, c 268, c 274, c 280, c 309, c 328, c 246, c
      319]) (by decide)) (live.request (bus := 223) (message := [c 100, c 166, c 286, c 233, c 335,
      c 293, c 198, c 240, c 322, c 303, c 223, c 376, c 312, c 255]) (by decide))
    obtain ⟨high, _⟩ := scope.frames stack store live
    obtain ⟨zero, base⟩ := scope.zero store live
    have smaller := lt_gap (live.natBound (col := 361) (by decide)) (by
      have gap := live.bound (s := ⟨c 5, (k (-1) +ₑ c 361 *ₑ k (-1)) +ₑ c 364, 426, 427⟩) (by
          decide) live.live
      simp only [total] at gap
      rwa [show (-1 + cell r.cur 364 + cell r.cur 361 * (-1) : F) = -1 + cell r.cur 361 * (-1) +
          cell r.cur 364 by grind])
    have lower : (cell r.cur 195).val < (cell r.cur 192).val :=
      Infer.below_at live (lo := 428) (by decide) (by decide) (by decide)
    have source : readE B d traces (cell r.cur 205) = .const (name d (cell r.cur 107)) (readL B
        traces (cell r.cur 404)) := by
      rw [(const_at B store live 205 107).1, (show cell r.cur 208 = cell r.cur 404 from live.column
          (rhs := c 404) (by decide))]
    have head : readE B d traces (cell r.cur 214) = .const (name d (cell r.cur 107)) (readL B traces
        (cell r.cur 404)) := by
      rw [(const_at B store live 214 107).1, (show cell r.cur 217 = cell r.cur 404 from live.column
          (rhs := c 404) (by decide))]
    have first' := (const_at B store live 169 107).2
    have test : cell r.cur 430 = if cell r.cur 349 = 0 then 1 else 0 :=
      live.test (value := c 349) (bit := 430) (inverse := 431) (by decide)
    have length := (length_at B store live 93).1
    have small := live.natBound (col := 367) (by decide)
    have small' := live.natBound (col := 373) (by decide)
    rw [(show cell r.cur 97 = cell r.cur 367 + cell r.cur 373 from live.column (rhs := c 367 +ₑ c
        373) (by decide))] at length
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm] at length
    have literal := Or.inl (b := readAct B d traces (cell r.cur 86) = [] ∧ ∃ ty val, readE B d
        traces (cell r.cur 157) = .letE ty val (.bvar 0) ∧ val.getAppFn = .const (name d (cell r.cur
        107)) (readL B traces (cell r.cur 404))) ((look.spine (live.request (bus := 15) (message :=
        [c 157, c 205, c 419]) (by decide))).1.trans source)
    have spread := npFvbAll_of_request store walks.fvbAll look (live.request (bus := 305) (message
        := [c 150, c 370 +ₑ c 380, k 0, k 0]) (by decide))
    simp only [total, zero] at spread
    have frame := below.frame lower (live.request (bus := 273) (message := [c 100, c 166, c 195, c
        361, c 86, c 397, c 390, c 383, c 404, c 150, c 178, c 185]) (by decide)) stack
    simp only [total] at frame
    rw [← show ConLeche.nestWalkStack ctx (readProg B d traces (cell r.cur 397) (cell r.cur 390)
        (cell r.cur 383)) (readA B d traces (cell r.cur 150)) = readProg B d traces (cell r.cur 397)
        (cell r.cur 390) (cell r.cur 383) from stack_keep spread] at frame
    exact cont_of_requests store walks look out scope high literal (live.request (bus := 257)
        (message := [c 100, c 166, k 1, k 0, c 230, c 157, c 410]) (by decide)) (live.request (bus
        := 181) (message := [c 410, c 376, c 370, (c 370 +ₑ c 380) +ₑ c 401, k 1]) (by decide))
      (live.request (bus := 15) (message := [c 410, c 214, c 93]) (by decide)) head (live.request
          (bus := 46) (message := [c 107, c 376, k 0]) (by decide)) (live.request (bus := 286)
          (message := [c 100, c 166, c 107, c 373, c 131]) (by decide)) length (live.request (bus :=
          198) (message := [c 93, c 373, c 342]) (by decide)) (live.request (bus := 182) (message :=
          [c 342, c 376, c 370, (c 370 +ₑ c 380) +ₑ c 401, k 0, k 0]) (by decide)) (live.request
          (bus := 197) (message := [c 93, c 373, c 150]) (by decide)) (live.request (bus := 196)
          (message := [c 150, (c 370 +ₑ c 380) +ₑ c 401, k 0]) (by decide))
      (live.request (bus := 189) (message := [c 150, (c 370 +ₑ c 380) +ₑ c 401, k 0]) (by decide))
          (live.request (bus := 275) (message := [c 100, c 166, c 397, (c 370 +ₑ c 380) +ₑ c 401, k
          0]) (by decide)) (live.request (bus := 281) (message := [c 100, c 166, (c 370 +ₑ c 380) +ₑ
          c 401, c 107, c 404, c 150, c 367, c 138]) (by decide)) (live.request (bus := 61) (message
          := [c 214, c 150, c 352]) (by decide)) (live.request (bus := 274) (message := [c 100, c
          166, c 86, c 352, k 0]) (by decide)) (live.request (bus := 8) (message := [c 178, k 0, c
          169]) (by decide)) first' (kind_nested test) smaller
      frame
  · have scope := out.scope (live.request (bus := 222) (message := [c 100, c 175, c 309, c 292, c
      388, c 261, c 258, c 280, c 271, c 286, c 274, c 277, c 283, c 289, c 318, c 337, c 255, c
      328]) (by decide)) (live.request (bus := 223) (message := [c 100, c 175, c 295, c 242, c 344,
      c 302, c 207, c 249, c 331, c 312, c 232, c 394, c 321, c 264]) (by decide))
    obtain ⟨high, _⟩ := scope.frames stack store live
    obtain ⟨zero, base⟩ := scope.zero store live
    have smaller := lt_gap (live.natBound (col := 379) (by decide)) (by
      have gap := live.bound (s := ⟨c 6, (k (-1) +ₑ c 379 *ₑ k (-1)) +ₑ c 382, 460, 461⟩) (by
          decide) live.live
      simp only [total] at gap
      rwa [show (-1 + cell r.cur 382 + cell r.cur 379 * (-1) : F) = -1 + cell r.cur 379 * (-1) +
          cell r.cur 382 by grind])
    have lower : (cell r.cur 204).val < (cell r.cur 201).val :=
      Infer.below_at live (lo := 462) (by decide) (by decide) (by decide)
    have source : readE B d traces (cell r.cur 214) = .const (name d (cell r.cur 116)) (readL B
        traces (cell r.cur 429)) := by
      rw [(const_at B store live 214 116).1, (show cell r.cur 217 = cell r.cur 429 from live.column
          (rhs := c 429) (by decide))]
    have head : readE B d traces (cell r.cur 223) = .const (name d (cell r.cur 116)) (readL B traces
        (cell r.cur 429)) := by
      rw [(const_at B store live 223 116).1, (show cell r.cur 226 = cell r.cur 429 from live.column
          (rhs := c 429) (by decide))]
    have first' := (const_at B store live 178 116).2
    have test : cell r.cur 464 = if cell r.cur 358 = 0 then 1 else 0 :=
      live.test (value := c 358) (bit := 464) (inverse := 465) (by decide)
    have length := (length_at B store live 93).1
    have small := live.natBound (col := 385) (by decide)
    have small' := live.natBound (col := 391) (by decide)
    rw [(show cell r.cur 97 = cell r.cur 385 + cell r.cur 391 from live.column (rhs := c 385 +ₑ c
        391) (by decide))] at length
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm] at length
    have empty := (nil_at B store live 86).1
    have binding := let_at B store live 166 370 435 107
    rw [bvar_zero_at B store live 107] at binding
    have literal : (readE B d traces (cell r.cur 166)).getAppFn = .const (name d (cell r.cur 116))
        (readL B traces (cell r.cur 429)) ∨ (readAct B d traces (cell r.cur 86) = [] ∧ ∃ ty val,
        readE B d traces (cell r.cur 166) = .letE ty val (.bvar 0) ∧ val.getAppFn = .const (name d
        (cell r.cur 116)) (readL B traces (cell r.cur 429))) :=
      .inr ⟨(show readAct B d traces (cell r.cur 86) = [] by rw [readAct, empty]; rfl), _, _,
          binding, (look.spine (live.request (bus := 15) (message := [c 435, c 214, c 453]) (by
          decide))).1.trans source⟩
    have spread := npFvbAll_of_request store walks.fvbAll look (live.request (bus := 305) (message
        := [c 159, c 388 +ₑ c 398, k 0, k 1]) (by decide))
    simp only [total, zero] at spread
    have frame := below.frame lower (live.request (bus := 273) (message := [c 100, c 175, c 204, c
        379, c 86, c 401, c 401, c 401, c 429, c 159, c 187, c 194]) (by decide)) (nil_stack (nil_at
        B store live 401).1).1
    simp only [total] at frame
    rw [(nil_stack (nil_at B store live 401).1).2, ← show ConLeche.nestWalkStack ctx (readProg B d
        traces (cell r.cur 422) (cell r.cur 415) (cell r.cur 408)) (readA B d traces (cell r.cur
        159)) = [] from stack_flat spread] at frame
    exact cont_of_requests store walks look out scope high literal (live.request (bus := 257)
        (message := [c 100, c 175, k 1, k 0, c 239, c 166, c 444]) (by decide)) (live.request (bus
        := 181) (message := [c 444, c 394, c 388, (c 388 +ₑ c 398) +ₑ c 426, k 1]) (by decide))
      (live.request (bus := 15) (message := [c 444, c 223, c 93]) (by decide)) head (live.request
          (bus := 46) (message := [c 116, c 394, k 0]) (by decide)) (live.request (bus := 286)
          (message := [c 100, c 175, c 116, c 391, c 140]) (by decide)) length (live.request (bus :=
          198) (message := [c 93, c 391, c 351]) (by decide)) (live.request (bus := 182) (message :=
          [c 351, c 394, c 388, (c 388 +ₑ c 398) +ₑ c 426, k 0, k 0]) (by decide)) (live.request
          (bus := 197) (message := [c 93, c 391, c 159]) (by decide)) (live.request (bus := 196)
          (message := [c 159, (c 388 +ₑ c 398) +ₑ c 426, k 0]) (by decide))
      (live.request (bus := 189) (message := [c 159, (c 388 +ₑ c 398) +ₑ c 426, k 0]) (by decide))
          (live.request (bus := 275) (message := [c 100, c 175, c 422, (c 388 +ₑ c 398) +ₑ c 426, k
          0]) (by decide)) (live.request (bus := 281) (message := [c 100, c 175, (c 388 +ₑ c 398) +ₑ
          c 426, c 116, c 429, c 159, c 385, c 147]) (by decide)) (live.request (bus := 61) (message
          := [c 223, c 159, c 361]) (by decide)) (live.request (bus := 274) (message := [c 100, c
          175, c 86, c 361, k 0]) (by decide)) (live.request (bus := 8) (message := [c 187, k 0, c
          178]) (by decide)) first' (kind_nested test) smaller
      frame
  · have scope := out.scope (live.request (bus := 222) (message := [c 100, c 175, c 309, c 292, c
      388, c 261, c 258, c 280, c 271, c 286, c 274, c 277, c 283, c 289, c 318, c 337, c 255, c
      328]) (by decide)) (live.request (bus := 223) (message := [c 100, c 175, c 295, c 242, c 344,
      c 302, c 207, c 249, c 331, c 312, c 232, c 394, c 321, c 264]) (by decide))
    obtain ⟨high, _⟩ := scope.frames stack store live
    obtain ⟨zero, base⟩ := scope.zero store live
    have smaller := lt_gap (live.natBound (col := 379) (by decide)) (by
      have gap := live.bound (s := ⟨c 7, (k (-1) +ₑ c 379 *ₑ k (-1)) +ₑ c 382, 453, 454⟩) (by
          decide) live.live
      simp only [total] at gap
      rwa [show (-1 + cell r.cur 382 + cell r.cur 379 * (-1) : F) = -1 + cell r.cur 379 * (-1) +
          cell r.cur 382 by grind])
    have lower : (cell r.cur 204).val < (cell r.cur 201).val :=
      Infer.below_at live (lo := 455) (by decide) (by decide) (by decide)
    have source : readE B d traces (cell r.cur 214) = .const (name d (cell r.cur 116)) (readL B
        traces (cell r.cur 422)) := by
      rw [(const_at B store live 214 116).1, (show cell r.cur 217 = cell r.cur 422 from live.column
          (rhs := c 422) (by decide))]
    have head : readE B d traces (cell r.cur 223) = .const (name d (cell r.cur 116)) (readL B traces
        (cell r.cur 422)) := by
      rw [(const_at B store live 223 116).1, (show cell r.cur 226 = cell r.cur 422 from live.column
          (rhs := c 422) (by decide))]
    have first' := (const_at B store live 178 116).2
    have test : cell r.cur 457 = if cell r.cur 358 = 0 then 1 else 0 :=
      live.test (value := c 358) (bit := 457) (inverse := 458) (by decide)
    have length := (length_at B store live 93).1
    have small := live.natBound (col := 385) (by decide)
    have small' := live.natBound (col := 391) (by decide)
    rw [(show cell r.cur 97 = cell r.cur 385 + cell r.cur 391 from live.column (rhs := c 385 +ₑ c
        391) (by decide))] at length
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.add_comm] at length
    have empty := (nil_at B store live 86).1
    have binding := let_at B store live 166 370 428 107
    rw [bvar_zero_at B store live 107] at binding
    have literal : (readE B d traces (cell r.cur 166)).getAppFn = .const (name d (cell r.cur 116))
        (readL B traces (cell r.cur 422)) ∨ (readAct B d traces (cell r.cur 86) = [] ∧ ∃ ty val,
        readE B d traces (cell r.cur 166) = .letE ty val (.bvar 0) ∧ val.getAppFn = .const (name d
        (cell r.cur 116)) (readL B traces (cell r.cur 422))) :=
      .inr ⟨(show readAct B d traces (cell r.cur 86) = [] by rw [readAct, empty]; rfl), _, _,
          binding, (look.spine (live.request (bus := 15) (message := [c 428, c 214, c 446]) (by
          decide))).1.trans source⟩
    have spread := npFvbAll_of_request store walks.fvbAll look (live.request (bus := 305) (message
        := [c 159, c 388 +ₑ c 398, k 0, k 0]) (by decide))
    simp only [total, zero] at spread
    have frame := below.frame lower (live.request (bus := 273) (message := [c 100, c 175, c 204, c
        379, c 86, c 415, c 408, c 401, c 422, c 159, c 187, c 194]) (by decide)) stack
    simp only [total] at frame
    rw [← show ConLeche.nestWalkStack ctx (readProg B d traces (cell r.cur 415) (cell r.cur 408)
        (cell r.cur 401)) (readA B d traces (cell r.cur 159)) = readProg B d traces (cell r.cur 415)
        (cell r.cur 408) (cell r.cur 401) from stack_keep spread] at frame
    exact cont_of_requests store walks look out scope high literal (live.request (bus := 257)
        (message := [c 100, c 175, k 1, k 0, c 239, c 166, c 437]) (by decide)) (live.request (bus
        := 181) (message := [c 437, c 394, c 388, (c 388 +ₑ c 398) +ₑ c 419, k 1]) (by decide))
      (live.request (bus := 15) (message := [c 437, c 223, c 93]) (by decide)) head (live.request
          (bus := 46) (message := [c 116, c 394, k 0]) (by decide)) (live.request (bus := 286)
          (message := [c 100, c 175, c 116, c 391, c 140]) (by decide)) length (live.request (bus :=
          198) (message := [c 93, c 391, c 351]) (by decide)) (live.request (bus := 182) (message :=
          [c 351, c 394, c 388, (c 388 +ₑ c 398) +ₑ c 419, k 0, k 0]) (by decide)) (live.request
          (bus := 197) (message := [c 93, c 391, c 159]) (by decide)) (live.request (bus := 196)
          (message := [c 159, (c 388 +ₑ c 398) +ₑ c 419, k 0]) (by decide))
      (live.request (bus := 189) (message := [c 159, (c 388 +ₑ c 398) +ₑ c 419, k 0]) (by decide))
          (live.request (bus := 275) (message := [c 100, c 175, c 415, (c 388 +ₑ c 398) +ₑ c 419, k
          0]) (by decide)) (live.request (bus := 281) (message := [c 100, c 175, (c 388 +ₑ c 398) +ₑ
          c 419, c 116, c 422, c 159, c 385, c 147]) (by decide)) (live.request (bus := 61) (message
          := [c 223, c 159, c 361]) (by decide)) (live.request (bus := 274) (message := [c 100, c
          175, c 86, c 361, k 0]) (by decide)) (live.request (bus := 8) (message := [c 187, k 0, c
          178]) (by decide)) first' (kind_nested test) smaller
      frame

end VLean.K.Nested.Walk
