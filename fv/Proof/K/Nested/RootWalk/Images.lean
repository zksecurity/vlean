import Proof.K.Nested.RootWalk.Premises

/-! `NpImgArr` and `NpCtorNf`, buses 290 and 291: the holes read back under a
frame stack, and the record of a walked constructor. -/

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

/-! ## Tables of images -/

/-- A table entry, with `bvar 0` standing for no image. -/
def realEntry : ConLeche.Expr → Option ConLeche.Expr
  | .bvar 0 => none
  | e => some e

/-- The lookup of `NpRepF` in a table of expressions. -/
def tableAt (table : List ConLeche.Expr) (i : Nat) : Option ConLeche.Expr :=
  table[i]?.bind realEntry

theorem tableLookup_term (N : Names) (table : List VLean.Expr) (i : Nat) :
    (Apps.tableLookup table i).map (term N id) = tableAt (table.map (term N id)) i := by
  simp only [Apps.tableLookup, tableAt, List.getElem?_map]
  cases table[i]? with
  | none => rfl
  | some x =>
    cases x with
    | bvar j => cases j <;> rfl
    | _ => rfl

theorem realEntry_of_ne {e : ConLeche.Expr} (h : e ≠ .bvar 0) : realEntry e = some e := by
  unfold realEntry
  split
  · exact absurd rfl h
  · rfl

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {B : Bundle} {K : Block} {block first : F}

theorem repF_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {e table out : F} (sent : Unit events 176 [e, table, out]) :
    readE B d traces out = (readE B d traces e).replaceFVars (tableAt (readA B d traces table)) := by
  refine (Apps.npRepF_conLeche_of_request store checks.apart.infer.get checks.apart.rep B.names
    sent).trans ?_
  exact congrArg (fun f => (readE B d traces e).replaceFVars f)
    (funext fun i => tableLookup_term B.names _ i)

theorem apps_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {f xs out : F} (sent : Unit events 61 [f, xs, out]) :
    readE B d traces out = ConLeche.Expr.mkAppN (readE B d traces f) (readA B d traces xs) := by
  have read := Judgment.Quotient.readsApps store checks.apps sent
  simp only [readE, readA, Shift.readTerm, Shift.readTerms, read, Select.term_apps]

/-- The operation of `NpMap` which replaces free variables by table entries,
at the names of a bundle. -/
theorem mapRep_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) {n1 n2 n3 table la xs ys : F}
    (sent : Unit events 175 [7, n1, n2, n3, table, la, xs, ys]) :
    readA B d traces ys =
      (readA B d traces xs).map (·.replaceFVars (tableAt (readA B d traces table))) := by
  induction rank : (readA B d traces xs).length using Nat.strong_induction_on
      generalizing n1 n2 n3 table la xs ys with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch checks.map (by decide : 175 ≠ 2) sent
    simp only [Close.mapMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨op, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      try exact absurd op (by decide)
    · have left := array_empty store live (start := 125) (by decide) (by decide)
      have right := array_empty store live (start := 132) (by decide) (by decide)
      simp [readA, Shift.readTerms, left, right]
    · have empty := array_empty store live (start := 122) (by decide) (by decide)
      have left := array_single store live (start := 138) (prior := 122) (entry := 129) (by decide)
        (by decide) (by decide) (by decide) empty
      have right := array_single store live (start := 168) (prior := 122) (entry := 159) (by decide)
        (by decide) (by decide) (by decide) empty
      have input := terms_concat (B := B) store checks
        (live.request (bus := 60) (message := [c 138, c 152, c 145]) (by decide))
      have output := terms_concat (B := B) store checks
        (live.request (bus := 60) (message := [c 168, c 182, c 175]) (by decide))
      have head := repF_of_request (B := B) store checks
        (live.request (bus := 176) (message := [c 129, c 100, c 159]) (by decide))
      have sent := live.request (bus := 175)
        (message := [k 7, c 113, c 116, c 119, c 100, c 107, c 152, c 182]) (by decide)
      simp only [total, readA, Shift.readTerms, left, right, List.map_cons, List.map_nil,
        List.singleton_append] at input output
      have rest := ih _ (by
        rw [← rank]
        simp only [readA, Shift.readTerms, input, List.length_cons]
        exact Nat.lt_succ_self _) sent rfl
      simp only [total] at head rest
      simp only [readA, Shift.readTerms] at rest ⊢
      rw [output, input, List.map_cons, rest]
      exact congrArg (· :: _) head

/-! ## The images of the holes -/

/-- The key term which a hole stack stores for a hole. -/
def keyTerm (h : ConLeche.NestHole) : ConLeche.Expr :=
  ConLeche.Expr.mkAppN (.const h.key.cname h.key.lvls) h.key.ds

theorem hiAt_eq (K : Block) (n : Nat) :
    K.ctx.hiAt n = K.shape.nP + K.shape.memberNames.length + n := rfl

private theorem mkAppN_const {n : ConLeche.Name} {us : List ConLeche.Level} :
    ∀ xs : List ConLeche.Expr, ConLeche.Expr.mkAppN (.const n us) xs ≠ .bvar 0 := by
  have shape : ∀ (xs : List ConLeche.Expr) (f : ConLeche.Expr), f.getAppFn = .const n us →
      (ConLeche.Expr.mkAppN f xs).getAppFn = .const n us := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun f h => ih (.app f x) h
  intro xs same
  have h := shape xs (.const n us) rfl
  rw [same] at h
  cases h

theorem image_ne (K : Block) : ∀ (prog : List ConLeche.NestHole) (i : Nat) (e : ConLeche.Expr),
    ConLeche.nestHoleImg K.ctx prog i = some e → e ≠ .bvar 0
  | [], i, e, h => by
    simp only [ConLeche.nestHoleImg] at h
    split at h
    · cases h; exact mkAppN_const _
    · cases h
  | p :: prog, i, e, h => by
    simp only [ConLeche.nestHoleImg] at h
    split at h
    · cases h; exact mkAppN_const _
    · exact image_ne K prog i e h

/-- No hole lies at or above the top of the stack. -/
theorem image_high (K : Block) : ∀ (prog : List ConLeche.NestHole) (i : Nat),
    K.ctx.hiAt prog.length ≤ i → ConLeche.nestHoleImg K.ctx prog i = none
  | [], i, h => by
    simp only [List.length_nil] at h
    simp only [ConLeche.nestHoleImg]
    exact ite_eq_right (by omega)
  | p :: prog, i, h => by
    simp only [List.length_cons, hiAt_eq] at h
    simp only [ConLeche.nestHoleImg]
    rw [ite_eq_right (by rw [hiAt_eq]; omega)]
    exact image_high K prog i (by rw [hiAt_eq]; omega)

/-- Below the member holes there is no image. -/
theorem image_low (K : Block) : ∀ (prog : List ConLeche.NestHole) (i : Nat),
    i < K.shape.nP → ConLeche.nestHoleImg K.ctx prog i = none
  | [], i, h => by
    simp only [ConLeche.nestHoleImg]
    exact ite_eq_right (fun x => absurd x.1 (Nat.not_le.mpr h))
  | p :: prog, i, h => by
    simp only [ConLeche.nestHoleImg]
    rw [ite_eq_right (by rw [hiAt_eq]; omega)]
    exact image_low K prog i h

/-- A member hole stands for the member at the block's levels and parameters. -/
theorem image_member (K : Block) {l : Nat} {n : ConLeche.Name}
    (found : K.shape.memberNames[l]? = some n) : ∀ prog : List ConLeche.NestHole,
    ConLeche.nestHoleImg K.ctx prog (K.shape.nP + l) =
      some (ConLeche.Expr.mkAppN (.const n K.levels) K.params)
  | [] => by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    simp only [ConLeche.nestHoleImg]
    rw [ite_eq_left ⟨Nat.le_add_right _ _, by rw [hiAt_eq]; omega⟩]
    change some (ConLeche.Expr.mkAppN (.const (K.shape.memberNames.getD
      (K.shape.nP + l - K.shape.nP) .anonymous) _) _) = _
    rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, found]
    rfl
  | p :: prog => by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    simp only [ConLeche.nestHoleImg]
    rw [ite_eq_right (by rw [hiAt_eq]; omega)]
    exact image_member K found prog

/-- A frame's hole stands for its key, with the parameters read back below the
hole itself. -/
theorem image_frame (K : Block) {h : ConLeche.NestHole} : ∀ (prog : List ConLeche.NestHole) (l : Nat),
    prog.reverse[l]? = some h →
    ConLeche.nestHoleImg K.ctx prog (K.ctx.hiAt l) =
      some (ConLeche.Expr.mkAppN (.const h.key.cname h.key.lvls)
        (h.key.ds.map (·.replaceFVars fun j =>
          if j < K.ctx.hiAt l then ConLeche.nestHoleImg K.ctx prog j else none)))
  | [], l, found => by simp at found
  | p :: prog, l, found => by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_reverse, List.length_cons] at inside
    rcases Nat.lt_or_ge l prog.length with below | top
    · rw [List.reverse_cons, List.getElem?_append_left (by simpa using below)] at found
      have rest := image_frame K prog l found
      have same : ∀ j ≤ K.ctx.hiAt l, ConLeche.nestHoleImg K.ctx (p :: prog) j =
          ConLeche.nestHoleImg K.ctx prog j := by
        intro j small
        simp only [ConLeche.nestHoleImg]
        exact ite_eq_right (by rw [hiAt_eq] at small ⊢; omega)
      rw [same _ (Nat.le_refl _), rest]
      congr 3
      funext e
      congr 1
      funext j
      split
      · exact (same j (by omega)).symm
      · rfl
    · obtain rfl : l = prog.length := by omega
      rw [List.reverse_cons, List.getElem?_append_right (by simp)] at found
      simp only [List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      have image : ConLeche.nestHoleImg K.ctx prog = fun j =>
          if j < K.ctx.hiAt prog.length then ConLeche.nestHoleImg K.ctx (p :: prog) j else none := by
        funext j
        split
        · rename_i small
          simp only [ConLeche.nestHoleImg]
          exact (ite_eq_right (Nat.ne_of_lt small)).symm
        · rename_i large
          exact image_high K prog j (Nat.not_lt.mp large)
      rw [← image]
      simp only [ConLeche.nestHoleImg, ite_true]

/-- The image table of the first `n` variables under a stack. -/
noncomputable def images (K : Block) (prog : List ConLeche.NestHole) (n : Nat) : List ConLeche.Expr :=
  (List.range n).map fun j => (ConLeche.nestHoleImg K.ctx prog j).getD (.bvar 0)

theorem images_succ (K : Block) (prog : List ConLeche.NestHole) (n : Nat) :
    images K prog (n + 1) =
      images K prog n ++ [(ConLeche.nestHoleImg K.ctx prog n).getD (.bvar 0)] := by
  simp [images, List.range_succ]

theorem tableAt_images (K : Block) (prog : List ConLeche.NestHole) (n : Nat) :
    tableAt (images K prog n) =
      fun j => if j < n then ConLeche.nestHoleImg K.ctx prog j else none := by
  funext j
  simp only [tableAt, images, List.getElem?_map]
  split
  · rename_i small
    rw [List.getElem?_range small]
    simp only [Option.map_some, Option.bind_some]
    cases image : ConLeche.nestHoleImg K.ctx prog j with
    | none => rfl
    | some e => exact realEntry_of_ne (image_ne K prog j e image)
  · rename_i large
    rw [List.getElem?_eq_none (by simpa using large)]
    rfl

/-- The full table is con-leche's image function. -/
theorem tableAt_full (K : Block) (prog : List ConLeche.NestHole) :
    tableAt (images K prog (K.ctx.hiAt prog.length)) = ConLeche.nestHoleImg K.ctx prog := by
  rw [tableAt_images]
  funext j
  split
  · rfl
  · rename_i large
    exact (image_high K prog j (Nat.not_lt.mp large)).symm

private theorem keyTerm_spine (h : ConLeche.NestHole) :
    (keyTerm h).getAppFn = .const h.key.cname h.key.lvls ∧ (keyTerm h).getAppArgs = h.key.ds := by
  rw [keyTerm, ConLeche.Expr.getAppFn_mkAppN, ConLeche.Expr.getAppArgs_mkAppN]
  exact ⟨rfl, rfl⟩

theorem names_length
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    {m : Member} {r : Frame} (live : Active params events m r) {start : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (readN B d traces (cell r.cur start)).length = (cell r.cur (start+4)).val ∧
      (cell r.cur (start+4)).val < 2 ^ 28 := by
  have h := Apart.array_length (B := B) store live mem
  exact ⟨by simpa [readN, readA, Shift.readTerms] using h.1, h.2⟩

/-- Every NpImgArr request computes the images of the variables below its
index, for each frame stack whose key terms the request carries. -/
theorem npImgArr_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkImg key = true)
    (reads : Outside events d traces block first B K) {pK pH pB i arr : F}
    (sent : Unit events 290 [block, first, pK, pH, pB, i, arr]) (prog : List ConLeche.NestHole)
    (stack : readA B d traces pK = prog.reverse.map keyTerm) :
    i.val ≤ K.ctx.hiAt prog.length ∧ readA B d traces arr = images K prog i.val := by
  induction rank : i.val using Nat.strong_induction_on generalizing i arr with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 290 ≠ 2) sent
    simp only [imgMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · have empty := array_empty store live (start := 86) (by decide) (by decide)
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [readA, Shift.readTerms, empty]
      rfl
    · have small := live.natBound (col := 242) (by decide)
      obtain ⟨next, _⟩ := Select.next_index small
      obtain ⟨high, below⟩ := ih _ (show (cell r.cur 242).val < (1 + cell r.cur 242 : F).val by omega)
        (live.request (bus := 290) (message := [c 100, c 116, c 287, c 280, c 273, c 242, c 86]) (by decide)) rfl
      have snoc := Judgment.Stuck.array_snoc live store (start := 93) (prior := 86) (entry := 245)
        (by decide) (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 86) (by decide))
        (live.column (rhs := c 245) (by decide))
      obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
        (message := [c 100, c 116, c 200, c 183, c 254, c 152, c 149, c 171, c 162, c 177, c 165,
          c 168, c 174, c 180, c 209, c 228, c 146, c 219]) (by decide))
      obtain ⟨ps, _, _, _, names, levels⟩ := reads.header (live.request (bus := 223)
        (message := [c 100, c 116, c 186, c 133, c 235, c 193, c 119, c 140, c 222, c 203, c 126,
          c 257, c 212, c 155]) (by decide))
      have entry := names_get (B := B) store checks (live.request (bus := 8)
        (message := [c 257, c 242 +ₑ c 254 *ₑ k (-1), c 264]) (by decide))
      have app := apps_of_request (B := B) store checks
        (live.request (bus := 61) (message := [c 107, c 186, c 245]) (by decide))
      have listed := (Select.expr_const store live (start := 264) (by decide)).2
        (live.column (rhs := k 3) (by decide))
      have slot : cell r.cur (264+2) = cell r.cur 294 := live.column (col := 266) (rhs := c 294) (by decide)
      have head := Select.head_const (B := B) store live (start := 107) (slot := 294) (us := 222)
        (by decide) (by decide) (by decide) (by decide)
      have offset := live.bound (s := ⟨c 49, c 242 +ₑ c 254 *ₑ k (-1), 318, 319⟩) (by decide) live.live
      have split := gap_val (Nat.lt_trans (live.natBound (col := 254) (by decide)) (by decide)) offset
        (right := cell r.cur 242) (by simp only [total]; grind)
      simp only [total] at high below nP ps names levels entry app split
      rw [listed, Replace.entryName, slot, names] at entry
      have image := image_member K entry prog
      rw [nP, split] at image
      refine ⟨?_, ?_⟩
      · have inside := (List.getElem?_eq_some_iff.mp entry).1
        rw [next, hiAt_eq, nP]
        omega
      · rw [next, images_succ, ← below, image]
        simp only [readA, Shift.readTerms, snoc, List.map_append, List.map_cons, List.map_nil]
        congr 2
        refine Eq.trans app ?_
        rw [head, ps, levels]
        rfl
    · have small := live.natBound (col := 242) (by decide)
      obtain ⟨next, _⟩ := Select.next_index small
      obtain ⟨high, below⟩ := ih _ (show (cell r.cur 242).val < (1 + cell r.cur 242 : F).val by omega)
        (live.request (bus := 290) (message := [c 100, c 107, c 307, c 300, c 293, c 242, c 86]) (by decide)) rfl
      have snoc := Judgment.Stuck.array_snoc live store (start := 93) (prior := 86) (entry := 245)
        (by decide) (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 86) (by decide))
        (live.column (rhs := c 245) (by decide))
      obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
        (message := [c 100, c 107, c 200, c 183, c 283, c 152, c 149, c 171, c 162, c 177, c 165,
          c 168, c 174, c 180, c 209, c 228, c 146, c 219]) (by decide))
      obtain ⟨_, _, _, _, names, _⟩ := reads.header (live.request (bus := 223)
        (message := [c 100, c 107, c 186, c 133, c 235, c 193, c 110, c 140, c 222, c 203, c 126,
          c 286, c 212, c 155]) (by decide))
      have count : (readN B d traces (cell r.cur 286)).length = (cell r.cur 290).val ∧
          (cell r.cur 290).val < 2 ^ 28 := names_length store live (start := 286) (by decide)
      have entry := terms_get (B := B) store checks (live.request (bus := 8)
        (message := [c 307, c 242 +ₑ c 283 *ₑ k (-1) +ₑ c 290 *ₑ k (-1), c 268]) (by decide))
      have spine := Apart.spine_of_request (B := B) store checks.apart
        (live.request (bus := 15) (message := [c 268, c 117, c 254]) (by decide))
      have mapped := mapRep_of_request (B := B) store checks (live.request (bus := 175)
        (message := [k 7, k 0, k 0, k 0, c 86, c 277, c 254, c 261]) (by decide))
      have app := apps_of_request (B := B) store checks
        (live.request (bus := 61) (message := [c 117, c 261, c 245]) (by decide))
      have offset := live.bound
        (s := ⟨c 50, c 242 +ₑ c 283 *ₑ k (-1) +ₑ c 290 *ₑ k (-1), 314, 315⟩) (by decide) live.live
      have base : (cell r.cur 283 + cell r.cur 290).val = (cell r.cur 290).val + (cell r.cur 283).val :=
        Select.val_add_small (live.natBound (col := 283) (by decide)) count.2
      have bound := live.natBound (col := 283) (by decide)
      have split := gap_val (left := cell r.cur 283 + cell r.cur 290) (right := cell r.cur 242)
        (by rw [base]; have := count.2; omega) offset (by simp only [total]; grind)
      simp only [total] at high below nP names entry spine mapped app split
      rw [stack, List.getElem?_map] at entry
      obtain ⟨h, found, term⟩ := Option.map_eq_some_iff.mp entry
      have position : K.ctx.hiAt (cell r.cur 242 + cell r.cur 283 * (-1) + cell r.cur 290 * (-1) : F).val =
          (cell r.cur 242).val := by
        rw [hiAt_eq, nP, ← names, count.1, ← split, base]
        omega
      have image := image_frame K prog _ found
      rw [position] at image
      refine ⟨?_, ?_⟩
      · have inside := (List.getElem?_eq_some_iff.mp found).1
        rw [List.length_reverse] at inside
        rw [next, ← position, hiAt_eq, hiAt_eq]
        omega
      · rw [next, images_succ, ← below, image]
        simp only [readA, Shift.readTerms, snoc, List.map_append, List.map_cons, List.map_nil]
        congr 2
        refine Eq.trans app ?_
        rw [mapped, below, tableAt_images, ← spine.1, ← spine.2, ← term, (keyTerm_spine h).1,
          (keyTerm_spine h).2]
        rfl
    · have small := live.natBound (col := 233) (by decide)
      obtain ⟨next, _⟩ := Select.next_index small
      obtain ⟨high, below⟩ := ih _ (show (cell r.cur 233).val < (1 + cell r.cur 233 : F).val by omega)
        (live.request (bus := 290) (message := [c 100, c 107, c 260, c 253, c 246, c 233, c 86]) (by decide)) rfl
      have snoc := Judgment.Stuck.array_snoc live store (start := 93) (prior := 86) (entry := 267)
        (by decide) (live.column (rhs := k 1) (by decide)) (live.column (rhs := c 86) (by decide))
        (live.column (rhs := c 267) (by decide))
      obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
        (message := [c 100, c 107, c 191, c 174, c 236, c 143, c 140, c 162, c 153, c 168, c 156,
          c 159, c 165, c 171, c 200, c 219, c 137, c 210]) (by decide))
      have less := lt_of_gap (right := cell r.cur 236) small
        (live.bound (s := ⟨c 51, k (-1) +ₑ c 233 *ₑ k (-1) +ₑ c 236, 276, 277⟩) (by decide) live.live)
        (by simp only [total]; grind)
      obtain ⟨_, value, tag, index, _⟩ := Apps.expr_at store live (start := 267) (by decide)
      have none' : readExpr (Arrays.withLevels d traces) traces (cell r.cur 267) = .bvar 0 := by
        rw [value]
        have kind : cell r.cur (267+1) = 0 := live.poly (e := c 268) (by decide)
        have zero : cell r.cur (267+2) = 0 := live.poly (e := c 269) (by decide)
        simp only [construct, tag, index, kind, zero]
        rfl
      simp only [total] at high below nP
      refine ⟨?_, ?_⟩
      · rw [next, hiAt_eq, nP]
        omega
      · rw [next, images_succ, ← below, image_low K prog _ (by omega)]
        simp only [readA, Shift.readTerms, snoc, List.map_append, List.map_cons, List.map_nil, none']
        rfl

/-- Every NpCtorNf request computes con-leche's `nestCtorNf` for each frame
stack whose key terms the request carries. -/
theorem npCtorNf_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (arrays : checkImg key = true) (inventory : checkCtorNf key = true)
    (reads : Outside events d traces block first B K) {pK pH pB hi us ds i nds cur rds rty : F}
    (sent : Unit events 291 [block, first, pK, pH, pB, hi, us, ds, i, nds, cur, rds, rty])
    (prog : List ConLeche.NestHole) (stack : readA B d traces pK = prog.reverse.map keyTerm)
    (cv : ConLeche.ConstantVal) (named : cv.name = name d i) :
    ConLeche.nestCtorNf K.ctx prog hi.val (readL B traces us) (readA B d traces ds) cv
        (readA B d traces nds) (readE B d traces cur) =
      ⟨name d i, readL B traces us, readA B d traces rds, readE B d traces rty⟩ := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 291 ≠ 2) sent
  simp only [ctorNfMembers, List.mem_singleton] at among
  subst among
  change [_, _, _, _, _, _, _, _, _, _, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
  obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
    (message := [c 93, c 149, c 236, c 219, c 284, c 188, c 185, c 207, c 198, c 213, c 201, c 204,
      c 210, c 216, c 245, c 264, c 182, c 255]) (by decide))
  obtain ⟨_, _, _, _, names, _⟩ := reads.header (live.request (bus := 223)
    (message := [c 93, c 149, c 222, c 166, c 271, c 229, c 152, c 176, c 258, c 239, c 159, c 287,
      c 248, c 191]) (by decide))
  have count : (readN B d traces (cell r.cur 287)).length = (cell r.cur 291).val ∧
      (cell r.cur 291).val < 2 ^ 28 := names_length store live (start := 287) (by decide)
  have depth : (readA B d traces (cell r.cur 315)).length = (cell r.cur 319).val ∧
      (cell r.cur 319).val < 2 ^ 28 := Apart.array_length store live (start := 315) (by decide)
  have table := (npImgArr_of_request store checks arrays reads (live.request (bus := 290)
    (message := [c 93, c 149, c 315, c 308, c 301, c 284 +ₑ c 291 +ₑ c 319, c 86]) (by decide))
    prog stack).2
  have closed := close_of_request (B := B) store checks (live.request (bus := 172)
    (message := [c 294, k 0, c 173, c 109, c 100]) (by decide))
  have type := repF_of_request (B := B) store checks (live.request (bus := 176)
    (message := [c 100, c 86, c 329]) (by decide))
  have mapped := mapRep_of_request (B := B) store checks (live.request (bus := 175)
    (message := [k 7, k 0, k 0, k 0, c 86, c 278, c 142, c 322]) (by decide))
  simp only [total] at nP names table closed type mapped
  rw [stack, List.length_map, List.length_reverse] at depth
  have top : (cell r.cur 284 + cell r.cur 291 + cell r.cur 319).val = K.ctx.hiAt prog.length := by
    rw [val_add_three (live.natBound (col := 284) (by decide)) count.2 depth.2, hiAt_eq, nP, ← names,
      count.1, depth.1]
  rw [table, top, tableAt_full] at type mapped
  rw [type, mapped, closed]
  simp only [ConLeche.nestCtorNf, named]

end VLean.K.Nested.RootWalk
