import Proof.K.Nested.Walk.Fields

/-! NpWalkFrame, NpWalkCtors and NpWalkTele: every checked request is a node of
con-leche's positivity walk, when the requests at smaller heights are. -/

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

/-! ## Telescopes -/

/-- Every NpWalkTele request is a telescope of the positivity walk, given the
requests at smaller heights. -/
theorem npWalkTele_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkTele key = true)
    (look : Lookups events d traces B)
    {h n act pK pH pB base nF j cur ks nds res : F}
    (sent : Unit events 271 [block, first, h, n, act, pK, pH, pB, base, nF, j, cur, ks, nds, res])
    (below : Below events d traces block first B ctx table P h) :
    TeleMeaning B d traces ctx P n act pK pH pB base nF j cur ks nds res := by
  intro stack
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 271 ≠ 2) sent
  simp only [teleMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · rw [readKinds, (nil_at B store live 121).1, (nil_at B store live 134).1]
    exact .teleNil
  · have less := Infer.le_at live (left := c 189) (right := c 195) (lo := 275)
      (live.natBound (col := 189) (by decide)) (by decide)
    have lower : (cell r.cur 157).val < (cell r.cur 154).val :=
      Infer.below_at live (lo := 277) (by decide) (by decide) (by decide)
    have less' := Infer.le_at live (left := c 192) (right := c 195) (lo := 279)
      (live.natBound (col := 192) (by decide)) (by decide)
    have lower' : (cell r.cur 160).val < (cell r.cur 154).val :=
      Infer.below_at live (lo := 281) (by decide) (by decide) (by decide)
    have shape := pi_at B store live 133 86 102
    have var := fvar_at B store live 145 (.add (c 120) (c 163)) 86
    have opened := look.inst (live.request (bus := 165) (message := [c 102, c 145, k 0, c 111]) (by
        decide))
    have kinds := (cons_at B store checks live 224 261 166 182 175).1
    have doms := (cons_at B store checks live 224 268 201 217 210).1
    have coded := bvar_at B store live 166 (c 130)
    have field := below.field lower (live.request (bus := 270) (message := [c 123, c 142, c 157, c
        189, c 95, c 245, c 238, c 231, c 120 +ₑ c 163, k 0, c 86, c 130, c 201]) (by decide)) stack
    have rest := below.tele lower' (live.request (bus := 271) (message := [c 123, c 142, c 160, c
        192, c 95, c 245, c 238, c 231, c 120, c 198, k 1 +ₑ c 163, c 111, c 182, c 217, c 252]) (by
        decide)) stack
    have count := (Select.next_index (live.natBound (col := 198) (by decide))).1
    have next := (Select.next_index (live.natBound (col := 163) (by decide))).1
    have depth : (cell r.cur 120 + cell r.cur 163).val = (cell r.cur 120).val + (cell r.cur 163).val
        := by
      have one := live.natBound (col := 120) (by decide)
      have two := live.natBound (col := 163) (by decide)
      rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
    simp only [total] at var opened field rest coded less less'
    rw [depth] at var field
    rw [next, opened, var] at rest
    rw [count, shape, doms, readKinds, kinds, List.map_cons, coded]
    exact .teleCons less field less' rest

/-! ## Constructors -/

theorem nodup_of {ns : List ConLeche.Name} (h : ns.Nodup) : ConLeche.Name.nodup ns = true := by
  induction ns with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp h
    simp only [ConLeche.Name.nodup, ih rest, Bool.and_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not]
    exact fresh

/-- Every NpWalkCtors request is a constructor list of the positivity walk,
given the requests at smaller heights. -/
theorem npWalkCtors_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkCtors key = true) (walks : WalkChecks key)
    (look : Lookups events d traces B) (out : Outside events d traces block first B ctx table P)
    {h n act pK pH pB hi us ds names holes cs i : F}
    (sent : Unit events 272 [block, first, h, n, act, pK, pH, pB, hi, us, ds, names, holes, cs, i])
    (below : Below events d traces block first B ctx table P h) :
    CtorsMeaning B d traces ctx table P n act pK pH pB hi us ds names holes cs i := by
  intro stack present
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 272 ≠ 2) sent
  simp only [ctorsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _ at payload
    simp only [total, List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  · have length := (length_at B store live 107).2.1
    have past : (readCtors table B d traces (cell r.cur 107)).drop (cell r.cur 124).val = [] :=
      drop_end (by rw [readCtors, List.length_map]; exact length) (show cell r.cur 124 = cell r.cur
          111 from live.column (rhs := c 111) (by decide))
    rw [past]
    exact .ctorsNil
  · have scope := out.scope (live.request (bus := 222) (message := [c 93, c 154, c 263, c 239, c
      345, c 208, c 205, c 227, c 218, c 233, c 221, c 224, c 230, c 236, c 272, c 291, c 202, c
      282]) (by decide)) (live.request (bus := 223) (message := [c 93, c 154, c 249, c 183, c 298, c
      256, c 169, c 193, c 285, c 266, c 176, c 348, c 275, c 211]) (by decide))
    have cover := Infer.le_at live (left := c 139) (right := c 447) (lo := 458)
      (live.natBound (col := 139) (by decide)) (by decide)
    have less := Infer.le_at live (left := c 336) (right := c 342) (lo := 460)
      (live.natBound (col := 336) (by decide)) (by decide)
    have lower : (cell r.cur 163).val < (cell r.cur 160).val :=
      Infer.below_at live (lo := 462) (by decide) (by decide) (by decide)
    have less' := Infer.le_at live (left := c 339) (right := c 342) (lo := 464)
      (live.natBound (col := 339) (by decide)) (by decide)
    have lower' : (cell r.cur 166).val < (cell r.cur 160).val :=
      Infer.below_at live (lo := 466) (by decide) (by decide) (by decide)
    have levels := (levels_length B store live 443).1
    have entry := look.getName (live.request (bus := 8) (message := [c 116, c 157, c 449]) (by
        decide))
    have slot := (const_at B store live 449 305).2
    obtain ⟨named, fields, arity, nodup, type, within⟩ := out.ctor (live.request (bus := 245)
        (message := [c 93, c 154, c 305, c 139, c 145, c 142, c 362]) (by decide))
    have inst := look.linst (live.request (bus := 174) (message := [c 145, c 443, c 434]) (by
        decide))
    have crest := npCrest_of_request store walks.crest look (live.request (bus := 289) (message :=
        [c 93, c 154, c 100, c 443, c 132, c 242, c 434, c 107]) (by decide)) present
    have typed : InferAt B.source B.stage B.params B.view (cell r.cur 190).val (readE B d traces
        (cell r.cur 107))
        (readE B d traces (cell r.cur 418)) :=
      Infer.npInfer_of_request store checks.apart.infer checks.apart.inferRows out.infer
          (live.request (bus := 253) (message := [c 93, c 154, k 1, c 199, c 190, c 107, c 418]) (by
          decide))
    have form := out.ctorNf (live.request (bus := 291) (message := [c 93, c 154, c 379, c 372, c
        365, c 190, c 443, c 132, c 305, c 355, c 123, c 393, c 409]) (by decide)) stack _ named
    have row := out.row (live.request (bus := 307) (message := [c 93, c 154, c 305, c 443, c 393, c
        409]) (by decide))
    have tele := below.tele lower (live.request (bus := 271) (message := [c 93, c 154, c 163, c 336,
        c 86, c 379, c 372, c 365, c 190, c 362, k 0, c 107, c 329, c 355, c 123]) (by decide))
        stack
    have unused := npU4_of_request store walks.u4 look (live.request (bus := 278) (message := [c 93,
        c 154, c 190, c 329, c 355, c 123, k 0]) (by decide))
    obtain ⟨fn, argv⟩ := look.spine (live.request (bus := 15) (message := [c 123, c 400, c 386]) (by
        decide))
    have head := Apart.fvar_at (B := B) store live (start := 400) (by decide) (by decide)
    have free := scope.occ_none look rfl (live.request (bus := 182) (message := [c 386, c 348, c
        345, c 190, k 0, k 0]) (by decide))
    have rest := below.ctors lower' (live.request (bus := 272) (message := [c 93, c 154, c 166, c
        339, c 86, c 379, c 372, c 365, c 190, c 443, c 132, c 100, c 242, c 116, k 1 +ₑ c 157]) (by
        decide)) stack present
    simp only [total] at cover less less' entry slot named fields arity nodup type within inst
    simp only [total] at crest form row tele unused fn argv free rest
    rw [slot] at entry
    have hit : (readCtors table B d traces (cell r.cur 116))[(cell r.cur 157).val]? =
        some (table (name d (cell r.cur 305))) := by
      rw [readCtors, List.getElem?_map, entry]
      rfl
    have stored : readE B d traces (cell r.cur 434) =
        (table (name d (cell r.cur 305))).1.type.instantiateLevelParams
          (table (name d (cell r.cur 305))).1.levelParams (readL B traces (cell r.cur 443)) := by
      rw [type]
      refine Eq.trans ?_ (instantiate_at nodup (within.trans arity.ge)
        (arity.le.trans (cover.trans levels.ge)))
      exact congrArg _ inst
    rw [sort_at B store live 418] at typed
    rw [stored] at crest
    rw [← fields] at tele
    rw [drop_step hit (live.natBound (col := 157) (by decide))]
    refine .ctorsCons (nodup_of nodup) crest typed (form ▸ row) less tele ?_ ?_ ?_ less' rest
    · refine List.any_eq_false.mpr fun q _ => ?_
      rw [Bool.not_eq_true]
      exact unused q (Nat.zero_le _)
    · rw [ConLeche.nestResHead, fn, head]
    · rw [argv]
      exact List.all_eq_true.mpr fun x mem => by rw [free x mem]; rfl

/-! ## Frames -/

/-- A frame, from its conditions on the parallel lists of names and types. -/
theorem frame_of_facts {n m : Nat} {act : List ConLeche.NestKey} {prog : List ConLeche.NestHole}
    {us : List ConLeche.Level} {ds : List ConLeche.Expr} {C : ConLeche.Name}
    {mates : List ConLeche.Name} {types : List ConLeche.Expr}
    {L ctors : List (ConLeche.ConstantVal × Nat)}
    (parallel : (C :: mates).length = types.length)
    (absent : ctx.names.contains C = false) (real : C ≠ ConLeche.quotName)
    (contained : ConLeche.nestContainer ctx C = some (ds.length, L))
    (nodup : (C :: mates).Nodup)
    (each : ∀ q, q < (C :: mates).length →
      MemberAt B ctx (ctx.hiAt prog.length) (C :: mates) types us ds q)
    (whole : mates = ConLeche.nestFrameMates ctx C)
    (grouped : ConLeche.groupCtors ctx ds.length (C :: mates) = some ctors) (less : m ≤ n)
    (walk : WalkAt B.source B.stage B.params B.view P ctx m
      (.ctors (ConLeche.grpKeys us ds ((C :: mates).zip types) ++ act)
        ((ConLeche.grpNews us ds (ctx.hiAt prog.length) ((C :: mates).zip types)).reverse ++ prog)
        (ctx.hiAt prog.length + types.length) us ds (C :: mates)
        (ConLeche.grpHoles (ctx.hiAt prog.length) ((C :: mates).zip types)) ctors)) :
    WalkAt B.source B.stage B.params B.view P ctx n
      (.frame act prog us ds ((C :: mates).zip types)) := by
  have fsts : ((C :: mates).zip types).map (·.1) = C :: mates := List.map_fst_zip parallel.le
  have size : ((C :: mates).zip types).length = types.length := by
    rw [List.length_zip, parallel, Nat.min_self]
  have member : ∀ p ∈ (C :: mates).zip types, (∃ nI, InstLit ctx (ctx.hiAt prog.length) ⟨p.1, us,
      ds⟩ nI p.2) ∧
      KeyAt B.source B.stage B.params B.view ctx (ctx.hiAt prog.length) p.1 us ds := by
    intro p mem
    obtain ⟨q, inside, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨a, ty, one, two, lit, typed, _⟩ := each q (by omega)
    rw [List.getElem_zip]
    rw [List.getElem?_eq_getElem (by omega)] at one two
    cases one
    cases two
    exact ⟨lit, typed⟩
  have front : (((C :: mates).zip types).headD default).1 = C := by
    cases types with
    | nil => cases parallel
    | cons => rfl
  refine .frame (ctors := ctors) ?_ ?_ ⟨L, ?_⟩ ?_ (fun p mem => (member p mem).1) ?_ ?_ ?_
    (fun p mem => (member p mem).2) less ?_
  · intro empty
    rw [empty] at fsts
    cases fsts
  · rw [front]
    exact ⟨absent, real⟩
  · rw [front]
    exact contained
  · rw [fsts]
    exact nodup
  · intro p mem
    rw [front]
    have inside : p.1 ∈ mates := by
      have := List.mem_map_of_mem (f := (·.1)) mem
      rw [List.map_tail, fsts] at this
      exact this
    obtain ⟨q, bound, hit⟩ := List.mem_iff_getElem.mp inside
    obtain ⟨a, ty, one, _, _, _, block⟩ := each (q + 1) (by simpa using bound)
    obtain ⟨h, zero, holds⟩ := block (Nat.succ_pos q)
    rw [List.getElem?_cons_succ, List.getElem?_eq_getElem bound, hit] at one
    cases one
    cases zero
    exact holds
  · rw [front, fsts, ← whole]
  · rw [fsts]
    exact grouped
  · rw [fsts, size]
    exact walk

/-- The stack which a frame pushes. -/
theorem push_stack {pK pH pB keys holes bases pK' pH' pB' : F} (look : Lookups events d traces B)
    (stack : Stack B d traces pK pH pB) {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    {hi : Nat} {names : List ConLeche.Name} {types : List ConLeche.Expr}
    (parallel : names.length = types.length)
    (newKeys : readA B d traces keys = names.map fun n => ConLeche.Expr.mkAppN (.const n us) ds)
    (newHoles : readA B d traces holes = types.mapIdx fun i ty => .fvar (hi + i) ty)
    (newBases : readA B d traces bases = names.map fun _ => .bvar hi)
    (one : Unit events 60 [pK, keys, pK']) (two : Unit events 60 [pH, holes, pH'])
    (three : Unit events 60 [pB, bases, pB']) :
    Stack B d traces pK' pH' pB' ∧ readProg B d traces pK' pH' pB' =
      (ConLeche.grpNews us ds hi (names.zip types)).reverse ++ readProg B d traces pK pH pB := by
  have ks := look.concat one
  have hs := look.concat two
  have bs := look.concat three
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have old := stack.holes
    rw [ks, hs, newKeys, newHoles, List.length_append, List.length_append, old]
    simp only [List.length_mapIdx, List.length_map, parallel]
  · have old := stack.bases
    rw [ks, bs, newKeys, newBases, List.length_append, List.length_append, old]
    simp only [List.length_map]
  · intro x mem
    rw [ks, newKeys] at mem
    rcases List.mem_append.mp mem with old | new
    · exact stack.keyed x old
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp new
      exact ⟨n, us, by rw [ConLeche.Expr.getAppFn_mkAppN]; rfl⟩
  · rw [readProg, ks, hs, bs, holesOf_append stack.holes stack.bases, List.reverse_append, newKeys,
      newHoles, newBases, holesOf_news us ds hi names types hi parallel]
    rfl

/-- Every NpWalkFrame request is a frame of the positivity walk, given the
requests at smaller heights. -/
theorem npWalkFrame_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkFrame key = true) (walks : WalkChecks key)
    (look : Lookups events d traces B) (out : Outside events d traces block first B ctx table P)
    {h n act pK pH pB us ds gN gT : F}
    (sent : Unit events 273 [block, first, h, n, act, pK, pH, pB, us, ds, gN, gT])
    (below : Below events d traces block first B ctx table P h) :
    FrameMeaning B d traces ctx P n act pK pH pB us ds gN gT := by
  intro stack
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 273 ≠ 2) sent
  simp only [frameMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  subst among
  change [_, _, _, _, _, _, _, _, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  have scope := out.scope (live.request (bus := 222) (message := [c 114, c 156, c 300, c 276, c 368,
      c 245, c 242, c 264, c 255, c 270, c 258, c 261, c 267, c 273, c 309, c 328, c 239, c 319])
      (by decide)) (live.request (bus := 223) (message := [c 114, c 156, c 286, c 226, c 335, c 293,
      c 212, c 233, c 322, c 303, c 219, c 371, c 312, c 248]) (by decide))
  obtain ⟨high, base⟩ := scope.frames stack store live
  have less := Infer.le_at live (left := c 355) (right := c 365) (lo := 465)
    (live.natBound (col := 355) (by decide)) (by decide)
  have lower : (cell r.cur 185).val < (cell r.cur 182).val :=
    Infer.below_at live (lo := 467) (by decide) (by decide) (by decide)
  have nil := (nil_at B store live 378).1
  have joined := (cons_at B store checks live 378 427 159 358 168).2
  rw [(const_at B store live 159 188).2] at joined
  have names : (readNames B d traces (cell r.cur 168)).length = (cell r.cur 172).val ∧ (cell r.cur
      172).val < 2 ^ 28 :=
    (length_at B store live 168).2
  have types := (length_at B store live 175).1
  have params' := (length_at B store live 142).1
  have absent := bit_false (look.member (live.request (bus := 46) (message := [c 188, c 371, k 0])
      (by decide)))
  rw [scope.names] at absent
  have contained := out.container (live.request (bus := 286) (message := [c 114, c 156, c 188, c
      146, c 135]) (by decide))
  have grouped := npGroupCtors_of_request store walks.groupCtors look out (live.request (bus := 287)
      (message := [c 114, c 156, c 146, c 168, k 0, c 128]) (by decide))
  obtain ⟨nodup, each⟩ := npGrpCheck_of_request store checks walks.grpCheck walks.instLit
    walks.instBind walks.keyAt look out (live.request (bus := 276) (message := [c 114, c 156, (c 368
        +ₑ c 375) +ₑ c 417, c 434, c 142, c 168, c 175, k 0]) (by decide))
  obtain ⟨newKeys, newBases⟩ := npGrpNews_of_request store checks walks.grpNews look (live.request
      (bus := 277) (message := [c 114, c 156, (c 368 +ₑ c 375) +ₑ c 417, c 434, c 142, c 168, c 175,
      k 0, c 342, c 279, c 107]) (by decide))
  have newHoles := look.holes (live.request (bus := 175) (message := [k 12, (c 368 +ₑ c 375) +ₑ c
      417, k 0, k 0, c 378, c 349, c 175, c 279]) (by decide)) nil
  obtain ⟨cv, caps, found, _, _, _, _, all⟩ := out.family (live.request (bus := 241) (message := [c
      114, c 156, k 0, c 188, c 440, c 456, c 453, c 450, c 100, c 443]) (by decide))
  have loop := npFrameMates_of_request store checks walks.mates look (live.request (bus := 288)
      (message := [c 114, c 156, c 188, c 100, c 104, c 121]) (by decide))
  have turned := look.reverseNames (live.request (bus := 108) (message := [c 121, c 149]) (by
      decide))
  have kept := npFilterNe_of_request store checks walks.filterNe look (live.request (bus := 306)
      (message := [c 149, c 188, k 0, c 358]) (by decide))
  have zero : (0 : F).val = 0 := rfl
  simp only [total, high, zero, List.drop_zero] at contained grouped nodup each newKeys newBases
  simp only [total, high, zero, List.drop_zero] at newHoles all loop turned kept less found
  have parallel : (readNames B d traces (cell r.cur 168)).length = (readA B d traces (cell r.cur
      175)).length := by
    rw [names.1, types, (show cell r.cur 172 = cell r.cur 179 from live.column (rhs := c 179) (by
        decide))]
  have whole : readNames B d traces (cell r.cur 358) =
      ConLeche.nestFrameMates ctx (name d (cell r.cur 188)) := by
    have block' : ConLeche.nestBlockOf ctx (name d (cell r.cur 188)) = readNames B d traces (cell
        r.cur 100) := by
      simp only [ConLeche.nestBlockOf, found, all]
    rw [drop_end (length_at B store live 100).2.1 rfl] at loop
    rw [ConLeche.nestFrameMates, block', loop, ← kept, turned]
    rfl
  obtain ⟨stack', pushed⟩ := push_stack look stack parallel newKeys newHoles newBases
    (live.request (bus := 60) (message := [c 413, c 342, c 420]) (by decide)) (live.request (bus :=
        60) (message := [c 399, c 279, c 406]) (by decide)) (live.request (bus := 60) (message := [c
        385, c 107, c 392]) (by decide))
  simp only [total] at stack' pushed
  have holes := newHoles.trans (grpHoles_zip _ _ _ parallel).symm
  have present : .bvar 0 ∉ readA B d traces (cell r.cur 279) := by
    rw [newHoles]
    intro mem
    obtain ⟨q, inside, same⟩ := List.mem_mapIdx.mp mem
    cases same
  have walk := below.ctors lower (live.request (bus := 272) (message := [c 114, c 156, c 185, c 355,
      c 93, c 420, c 406, c 392, ((c 172 +ₑ c 368) +ₑ c 375) +ₑ c 417, c 434, c 142, c 168, c 279, c
      128, k 0]) (by decide)) stack' present
  have active : readAct B d traces (cell r.cur 93) =
      ConLeche.grpKeys (readL B traces (cell r.cur 434)) (readA B d traces (cell r.cur 142))
        (readGroup B d traces (cell r.cur 168) (cell r.cur 175)) ++ readAct B d traces (cell r.cur
            86) := by
    have joint := look.concat (live.request (bus := 60) (message := [c 342, c 86, c 93]) (by
        decide))
    simp only [total] at joint
    rw [readAct, joint, List.map_append, readGroup, grpKeys_zip _ _ _ _ parallel, newKeys,
        List.map_map]
    refine congrArg (· ++ _) (List.map_congr_left fun n _ => ?_)
    exact keyOf_app _ _ _
  have top : (cell r.cur 172 + cell r.cur 368 + cell r.cur 375 + cell r.cur 417).val =
      ctx.hiAt (readProg B d traces (cell r.cur 413) (cell r.cur 399) (cell r.cur 385)).length +
        (readA B d traces (cell r.cur 175)).length := by
    rw [show cell r.cur 172 + cell r.cur 368 + cell r.cur 375 + cell r.cur 417 =
      (cell r.cur 368 + cell r.cur 375 + cell r.cur 417) + cell r.cur 172 by grind, Fin.val_add,
          high, ← parallel]
    have count := names.1
    have few := names.2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [total, zero, List.drop_zero, top, active, pushed, holes] at walk
  rw [← params'] at contained grouped
  rw [readGroup] at walk ⊢
  rw [joined] at walk parallel nodup each grouped ⊢
  exact frame_of_facts parallel absent (name_ne_quot _ _) contained nodup
    (fun q inside => each q (Nat.zero_le _) inside) whole grouped less walk

end VLean.K.Nested.Walk
