import Proof.K.Nested.RootWalk.Frame
import Proof.K.Nested.RootWalk.Images

/-! `NpSeedFuel`, `NpSeedMap` and `NpSeedOk`, buses 301, 304 and 302: the
walk of one recursor class from its seed. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl Expressions CoreSoundness
open Core.Families.Nested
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
  {d : Decoders} {B : Bundle} {K : Block} {block first : F}

/-! ## Fuel -/

/-- The fuel of a seed with parameters `ds`. -/
def seedFuel (ds : List ConLeche.Expr) : Nat :=
  ds.foldl (fun a e => max a (ConLeche.whnfWalkFuel e)) ConLeche.fuelSlack

theorem seedFuel_succ {ds : List ConLeche.Expr} {j : Nat} {e : ConLeche.Expr}
    (entry : ds[j]? = some e) :
    seedFuel (ds.take (j + 1)) = max (seedFuel (ds.take j)) (ConLeche.whnfWalkFuel e) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp entry
  rw [List.take_succ_eq_append_getElem inside, seedFuel, List.foldl_append]
  rfl

/-- Every NpSeedFuel request computes the fuel of the parameters below its
index. -/
theorem npSeedFuel_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkSeedFuel key = true) {ds j acc : F}
    (sent : Unit events 301 [block, first, ds, j, acc]) :
    acc.val = seedFuel ((readA B d traces ds).take j.val) ∧ acc.val < 2 ^ 28 := by
  induction rank : j.val using Nat.strong_induction_on generalizing j acc with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 301 ≠ 2) sent
    simp only [seedFuelMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · exact ⟨rfl, by decide⟩
    · have small := live.natBound (col := 121) (by decide)
      obtain ⟨next, _⟩ := Select.next_index small
      obtain ⟨before, _⟩ := ih _ (show (cell r.cur 121).val < (1 + cell r.cur 121 : F).val by omega)
        (live.request (bus := 301) (message := [c 92, c 118, c 111, c 121, c 86]) (by decide)) rfl
      have entry := terms_get (B := B) store checks
        (live.request (bus := 8) (message := [c 111, c 121, c 99]) (by decide))
      have depth := Occur.npDepth_of_request store checks.depth B.names
        (live.request (bus := 187) (message := [c 99, c 108]) (by decide))
      have old := live.natBound (col := 86) (by decide)
      have deep := live.natBound (col := 108) (by decide)
      have new := live.natBound (col := 89) (by decide)
      have offset := live.bound
        (s := ⟨c 61, k 1024 +ₑ c 86 *ₑ k (-1) +ₑ c 108 +ₑ c 125 *ₑ k 2, 126, 127⟩)
        (by decide) live.live
      have part := live.poly
        (e := Swirl.Expr.sub (c 124 *ₑ (k (-1024) +ₑ c 86 +ₑ c 108 *ₑ k (-1))) (c 125)) (by decide)
      have sum : cell r.cur 89 = 1024 + cell r.cur 108 + cell r.cur 125 :=
        live.column (rhs := k 1024 +ₑ c 108 +ₑ c 125) (by decide)
      obtain ⟨b, bit⟩ := Judgment.Stuck.bit live (col := 124) (by decide)
      simp only [total] at before entry offset part
      refine ⟨?_, new⟩
      rw [next, seedFuel_succ entry, ← before]
      change _ = max _ ((readE B d traces (cell r.cur 99)).depth + 1024)
      change (cell r.cur 108).val = (readE B d traces (cell r.cur 99)).depth at depth
      rw [← depth]
      have lit : (1024 : F).val = 1024 := by decide
      have deepened := Select.val_add_small (x := 1024) (by decide) deep
      cases b with
      | false =>
        have off : cell r.cur 124 = 0 := bit
        have none' : cell r.cur 125 = 0 := by rw [off] at part; grind
        have total' : cell r.cur 89 = 1024 + cell r.cur 108 := by rw [sum, none']; grind
        have split := gap_val (Nat.lt_trans old (by decide)) offset
          (right := 1024 + cell r.cur 108) (by rw [none']; grind)
        rw [total']
        omega
      | true =>
        have on' : cell r.cur 124 = 1 := bit
        have extra : cell r.cur 125 = cell r.cur 86 - (1024 + cell r.cur 108) := by
          rw [on'] at part; grind
        have total' : cell r.cur 89 = cell r.cur 86 := by rw [sum, extra]; grind
        have split := gap_val (left := 1024 + cell r.cur 108) (right := cell r.cur 86)
          (by omega) offset (by rw [extra]; grind)
        rw [total']
        omega

/-! ## Parameters -/

theorem openers_append {xs ys : List ConLeche.Expr} (left : Openers xs) (right : Openers ys) :
    Openers (xs ++ ys) :=
  fun x mem => (List.mem_append.mp mem).elim (left x) (right x)

/-- In a table of free variables every entry is an image. -/
theorem tableAt_openers {xs : List ConLeche.Expr} (h : Openers xs) (i : Nat) :
    tableAt xs i = xs[i]? := by
  unfold tableAt
  cases found : xs[i]? with
  | none => rfl
  | some x =>
    obtain ⟨_, _, rfl⟩ := h x (List.mem_of_getElem? found)
    rfl

theorem tableAt_keyMap {xs ys : List ConLeche.Expr} (left : Openers xs) (right : Openers ys) :
    tableAt (xs ++ ys) = ConLeche.nestKeyMap xs ys := by
  funext i
  rw [tableAt_openers (openers_append left right), ConLeche.nestKeyMap]
  split
  · exact List.getElem?_append_left (by omega)
  · exact List.getElem?_append_right (by omega)

/-- A seed parameter: member applications become the holes `hs`. -/
def seedParam (K : Block) (hs : List ConLeche.Expr) (e : ConLeche.Expr) : ConLeche.Expr :=
  (e.replaceApps (ConLeche.nestCanonSub K.shape.memberNames K.levels K.shape.nP) 0
    K.shape.nP).replaceFVars (ConLeche.nestKeyMap K.params hs)

theorem npSeedMap_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkSeedMap key = true)
    (slots : Function.Injective d.slot) (reads : Outside events d traces block first B K)
    (openP : Openers K.params) {hs xs ys : F} (openH : Openers (readA B d traces hs))
    (sent : Unit events 304 [block, first, hs, xs, ys]) :
    readA B d traces ys = (readA B d traces xs).map (seedParam K (readA B d traces hs)) := by
  induction rank : (readA B d traces xs).length using Nat.strong_induction_on
      generalizing xs ys with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 304 ≠ 2) sent
    simp only [seedMapMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
    · rw [readA_empty (array_empty store live (start := 103) (by decide) (by decide)),
        readA_empty (array_empty store live (start := 110) (by decide) (by decide))]
      rfl
    · obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
        (message := [c 86, c 93, c 184, c 160, c 233, c 129, c 126, c 148, c 139, c 154, c 142, c 145,
          c 151, c 157, c 193, c 212, c 123, c 203]) (by decide))
      obtain ⟨ps, _, _, _, names, levels⟩ := reads.header (live.request (bus := 223)
        (message := [c 86, c 93, c 170, c 110, c 219, c 177, c 96, c 117, c 206, c 187, c 103, c 236,
          c 196, c 132]) (by decide))
      have empty := array_empty store live (start := 243) (by decide) (by decide)
      have left := array_single store live (start := 250) (prior := 243) (entry := 264) (by decide)
        (by decide) (by decide) (by decide) empty
      have right := array_single store live (start := 257) (prior := 243) (entry := 287) (by decide)
        (by decide) (by decide) (by decide) empty
      have input := terms_concat (B := B) store checks
        (live.request (bus := 60) (message := [c 250, c 280, c 273]) (by decide))
      have output := terms_concat (B := B) store checks
        (live.request (bus := 60) (message := [c 257, c 303, c 296]) (by decide))
      have table := terms_concat (B := B) store checks
        (live.request (bus := 60) (message := [c 170, c 163, c 226]) (by decide))
      have replaced := replaceApps_of_request (B := B) store checks slots
        (live.request (bus := 179) (message := [c 264, c 236, c 206, k 0, c 233, c 310]) (by decide))
      have mapped := repF_of_request (B := B) store checks
        (live.request (bus := 176) (message := [c 310, c 226, c 287]) (by decide))
      have sent := live.request (bus := 304) (message := [c 86, c 93, c 163, c 280, c 303])
        (by decide)
      simp only [total] at nP ps names levels input output table replaced mapped
      have left : readA B d traces (cell r.cur 250) = [readE B d traces (cell r.cur 264)] := by
        simp only [readA, Shift.readTerms, left, List.map_cons, List.map_nil]
      have right : readA B d traces (cell r.cur 257) = [readE B d traces (cell r.cur 287)] := by
        simp only [readA, Shift.readTerms, right, List.map_cons, List.map_nil]
      rw [left, List.singleton_append] at input
      rw [right, List.singleton_append] at output
      have rest := ih _ (by
        rw [← rank, input, List.length_cons]
        exact Nat.lt_succ_self _) sent rfl
      simp only [total] at rest
      have head : readE B d traces (cell r.cur 287) =
          seedParam K (readA B d traces (cell r.cur 163)) (readE B d traces (cell r.cur 264)) := by
        rw [mapped, table, ps, tableAt_keyMap openP openH, replaced, names, levels, ← nP]
        rfl
      rw [output, input, List.map_cons, rest, head]

/-! ## Seeds -/

/-- The layouts which the seed rule uses. -/
structure SeedChecks (key : OracleCircuit) : Prop where
  map : checkSeedMap key = true
  fuel : checkSeedFuel key = true
  seed : checkSeed key = true

/-- Every NpSeedOk request has the certificate of the seed of its class. -/
theorem npSeedOk_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (layouts : SeedChecks key) (slots : Function.Injective d.slot)
    (reads : Outside events d traces block first B K)
    (walk : Walk events d traces block first B K) (openP : Openers K.params)
    (openH : Openers K.holes) {i : F} (sent : Unit events 302 [block, first, i]) :
    ∃ M, K.classes[i.val]? = some M ∧
      SeedCertAt B.source B.stage B.params B.view K.rows K.ctx
        (ConLeche.nestSeedOf K.ctx K.holes M.ind M.lvls M.ds M.nPc) := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch layouts.seed (by decide : 302 ≠ 2) sent
  simp only [seedMembers, List.mem_singleton] at among
  subst among
  change [_, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl⟩ := payload
  obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
    (message := [c 89, c 122, c 241, c 224, c 325, c 193, c 190, c 212, c 203, c 218, c 206,
       c 209, c 215, c 221, c 250, c 269, c 187, c 260]) (by decide))
  obtain ⟨_, holes, _, _, names, _⟩ := reads.header (live.request (bus := 223)
    (message := [c 89, c 122, c 227, c 174, c 276, c 234, c 160, c 181, c 263, c 244, c 167,
       c 331, c 253, c 196]) (by decide))
  obtain ⟨M, found, ind, lvls, ds, nPc⟩ := reads.cls (live.request (bus := 232)
    (message := [c 89, c 122, c 96, c 283, c 307, c 108, c 328, c 322, k 0, c 316, c 125])
    (by decide))
  have mapped := npSeedMap_of_request (B := B) store checks layouts.map slots reads openP
    (hs := cell r.cur 174) (by rw [show readA B d traces (cell r.cur 174) = _ from holes]; exact openH)
    (live.request (bus := 304) (message := [c 89, c 122, c 174, c 108, c 115]) (by decide))
  have inst := walk.instLit (live.request (bus := 281)
    (message := [c 89, c 122, c 325 +ₑ c 335, c 283, c 307, c 115, c 319, c 99]) (by decide))
  have framed := walk.frame (live.request (bus := 273)
    (message := [c 89, c 122, c 157, c 313, c 338, c 338, c 338, c 338, c 307, c 115, c 143,
       c 150]) (by decide))
  have head := names_get (B := B) store checks
    (live.request (bus := 8) (message := [c 143, k 0, c 134]) (by decide))
  obtain ⟨fuel, top⟩ := npSeedFuel_of_request (B := B) store checks layouts.fuel
    (live.request (bus := 301) (message := [c 89, c 122, c 115, c 119, c 86]) (by decide))
  have empty : readA B d traces (cell r.cur 338) = [] :=
    readA_empty (array_empty store live (start := 338) (by decide) (by decide))
  have width : (readA B d traces (cell r.cur 115)).length = (cell r.cur 119).val :=
    (Apart.array_length store live (start := 115) (by decide)).1
  have count : cell r.cur 119 = cell r.cur 328 := live.column (rhs := c 328) (by decide)
  have offset := live.bound (s := ⟨c 64, c 86 +ₑ c 313 *ₑ k (-1), 345, 346⟩) (by decide) live.live
  simp only [total] at nP holes names found ind lvls ds nPc mapped inst framed head fuel
  have base : (cell r.cur 325 + cell r.cur 335 : F).val = K.ctx.hiAt 0 :=
    root_base store live (start := 331) (by decide) (live.natBound (col := 325) (by decide)) nP names
  obtain ⟨grp, first', _, walked⟩ := framed empty empty empty empty
  have params' : readA B d traces (cell r.cur 115) =
      (ConLeche.nestSeedOf K.ctx K.holes M.ind M.lvls M.ds M.nPc).1.ds := by
    rw [mapped, holes, ds]
    rfl
  have less := gap_val (left := cell r.cur 313) (right := cell r.cur 86)
    (Nat.lt_trans (live.natBound (col := 313) (by decide)) (by decide)) offset
    (by simp only [total]; grind)
  rw [← width, List.take_length, params'] at fuel
  rw [base, lvls, params', ← ind] at inst
  rw [lvls, params'] at walked
  refine ⟨M, found, _, _, _, grp, inst, ?_, walked, ?_, ?_⟩
  · rw [← params', width, count, ← nPc]
    rfl
  · have const : Replace.entryName B.names
        (readExpr (Arrays.withLevels d traces) traces (cell r.cur 134)) = name d (cell r.cur 283) := by
      obtain ⟨_, value, tag, slot, _⟩ := Apps.expr_at store live (start := 134) (by decide)
      have three : cell r.cur (134+1) = 3 := live.column (col := 135) (rhs := k 3) (by decide)
      have same : cell r.cur (134+2) = cell r.cur 283 :=
        live.column (col := 136) (rhs := c 283) (by decide)
      rw [value]
      simp only [construct, tag, slot, three, same]
      rfl
    have entry : (grp.map (·.1))[0]? = some M.ind := by
      rw [first', ind]
      exact head.trans (congrArg some const)
    cases grp with
    | nil => cases entry
    | cons g rest => exact Option.some.inj entry
  · change _ ≤ seedFuel _
    rw [← fuel]
    omega

end VLean.K.Nested.RootWalk
