import Proof.K.Nested.RootWalk.Root

/-! `NpRootTele` to `NpRootOk`, buses 295 to 298, 300 and 303: the root
frame's constructor walks with their fuel, the constructor loops over the
members of the block, and the root certificate. -/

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

/-- The abstracted type of a constructor of the block. -/
abbrev Block.crest (K : Block) (x : ConLeche.ConstantVal × Nat) : Option ConLeche.Expr :=
  ConLeche.nestCrest K.shape.memberNames K.levels K.params K.holes (K.typeOf x)

theorem readA_empty {xs : F}
    (h : Arrays.readArray (Arrays.withLevels d traces) traces xs = []) : readA B d traces xs = [] := by
  simp [readA, Shift.readTerms, h]

/-- The base index of the root frame. -/
theorem root_base (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    {m : Member} {r : Frame} (live : Active params events m r) {start : Nat} {nP : F}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads) (small : nP.val < 2 ^ 28)
    (count : K.shape.nP = nP.val)
    (names : readN B d traces (cell r.cur start) = K.shape.memberNames) :
    (nP + cell r.cur (start+4) : F).val = K.ctx.hiAt 0 := by
  have size := names_length (B := B) store live mem
  rw [Select.val_add_small small size.2, hiAt_eq, count, ← names, size.1]
  omega

/-! ## Root telescopes -/

theorem npRootTele_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (fields : checkFields key = true) (abs : checkAbsCtor key = true)
    (inventory : checkRootTele key = true) (reads : Outside events d traces block first B K)
    (walk : Walk events d traces block first B K) (openP : Openers K.params)
    (openH : Openers K.holes) {t j : F} (sent : Unit events 295 [block, first, t, j]) :
    ∃ M x, K.shape.members[t.val]? = some M ∧ M.ctors[j.val]? = some x ∧
      RootTeleAt B.source B.stage B.params B.view K.rows K.ctx K.holes x := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 295 ≠ 2) sent
  simp only [rootTeleMembers, List.mem_singleton] at among
  subst among
  change [_, _, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
  obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
    (message := [c 86, c 138, c 225, c 208, c 280, c 177, c 174, c 196, c 187, c 202, c 190,
      c 193, c 199, c 205, c 234, c 253, c 171, c 244]) (by decide))
  obtain ⟨ps, holes, _, _, names, levels⟩ := reads.header (live.request (bus := 223)
    (message := [c 86, c 138, c 211, c 158, c 260, c 218, c 144, c 165, c 247, c 228, c 151,
      c 283, c 237, c 180]) (by decide))
  obtain ⟨M, x, member, ctor, _, count, type⟩ := reads.ctor (live.request (bus := 227)
    (message := [c 86, c 138, c 331, c 267, c 307, c 297, c 111, c 120]) (by decide))
  have crest := walk.crest (live.request (bus := 289)
    (message := [c 86, c 138, c 283, c 247, c 211, c 158, c 120, c 102]) (by decide))
  have empty : readA B d traces (cell r.cur 300) = [] :=
    readA_empty (array_empty store live (start := 300) (by decide) (by decide))
  have tele := walk.tele (live.request (bus := 271)
    (message := [c 86, c 138, c 141, c 277, c 300, c 300, c 300, c 300, c 280 +ₑ c 287, c 297,
       k 0, c 102, c 270, c 290, c 129]) (by decide))
  have closed := close_of_request (B := B) store checks (live.request (bus := 172)
    (message := [c 290, k 0, c 280 +ₑ c 287, c 129, c 93]) (by decide))
  have abstracted := npAbsCtor_of_request store checks fields abs reads (live.request (bus := 294)
    (message := [c 86, c 138, c 307, c 297, c 93]) (by decide)) x
  simp only [total] at nP ps holes names levels member ctor count type crest tele closed abstracted
  have base : (cell r.cur 280 + cell r.cur 287 : F).val = K.ctx.hiAt 0 :=
    root_base store live (start := 283) (by decide) (live.natBound (col := 280) (by decide)) nP names
  obtain ⟨kinds, tele⟩ := tele empty empty empty empty
  have crest := crest (ps ▸ openP) (holes ▸ openH)
  rw [names, levels, ps, holes, type] at crest
  rw [base, ← count] at tele
  refine ⟨M, x, member, ctor, _, _, kinds, _, _, crest, tele, ?_⟩
  rw [← base, ← closed]
  exact abstracted count

/-! ## Fuel -/

/-- Every NpRootFuel request bounds its fuel by con-leche's fuel for the
constructors of the member from its index on. -/
theorem npRootFuel_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkRootFuel key = true)
    (reads : Outside events d traces block first B K)
    (walk : Walk events d traces block first B K) (openP : Openers K.params)
    (openH : Openers K.holes) {t j n : F} (sent : Unit events 296 [block, first, t, j, n]) :
    ∀ M, K.shape.members[t.val]? = some M → ∀ l, j.val ≤ l → ∀ x, M.ctors[l]? = some x →
      ∀ crest, K.crest x = some crest → n.val ≤ ConLeche.whnfWalkFuel crest := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 296 ≠ 2) sent
    simp only [rootFuelMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
      intro M member l later x ctor crest found
    · obtain ⟨M', member', _, count, _⟩ := reads.member (live.request (bus := 226)
        (message := [c 86, c 93, c 132, c 108, c 105, c 102, c 135, c 144]) (by decide))
      have stop : cell r.cur 96 = cell r.cur 102 := live.column (rhs := c 102) (by decide)
      simp only [total] at member' count
      obtain rfl := Option.some.inj (member'.symm.trans member)
      have inside := (List.getElem?_eq_some_iff.mp ctor).1
      rw [count, ← stop] at inside
      omega
    · have small := live.natBound (col := 273) (by decide)
      obtain ⟨next, less⟩ := Select.next_index small
      rcases Nat.eq_or_lt_of_le later with here | later
      swap
      · exact ih _ (show 2 ^ 28 - (1 + cell r.cur 273 : F).val < 2 ^ 28 - (cell r.cur 273).val from less)
          (live.request (bus := 296) (message := [c 86, c 147, c 292, k 1 +ₑ c 273, c 276])
            (by decide)) rfl M member l (by
              change (1 + cell r.cur 273 : F).val ≤ l
              omega) x ctor crest found
      subst here
      obtain ⟨ps, holes, _, _, names, levels⟩ := reads.header (live.request (bus := 223)
        (message := [c 86, c 147, c 217, c 164, c 266, c 224, c 150, c 171, c 253, c 234, c 157,
          c 282, c 243, c 186]) (by decide))
      obtain ⟨M', x', member', ctor', _, _, type⟩ := reads.ctor (live.request (bus := 227)
        (message := [c 86, c 147, c 292, c 273, c 102, c 289, c 126, c 135]) (by decide))
      have crest' := walk.crest (live.request (bus := 289)
        (message := [c 86, c 147, c 282, c 253, c 217, c 164, c 135, c 93]) (by decide))
      have depth := Occur.npDepth_of_request store checks.depth B.names
        (live.request (bus := 187) (message := [c 93, c 144]) (by decide))
      have offset := live.bound (s := ⟨c 68, k 1024 +ₑ c 144 +ₑ c 276 *ₑ k (-1), 295, 296⟩)
        (by decide) live.live
      simp only [total] at ps holes names levels member' ctor' type crest' depth
      obtain rfl := Option.some.inj (member'.symm.trans member)
      obtain rfl := Option.some.inj (ctor'.symm.trans ctor)
      have crest' := crest' (ps ▸ openP) (holes ▸ openH)
      rw [names, levels, ps, holes, type] at crest'
      obtain rfl := Option.some.inj (crest'.symm.trans found)
      have split := gap_val
        (Nat.lt_trans (live.natBound (col := 276) (by decide)) (by decide)) offset
        (right := 1024 + cell r.cur 144) (by simp only [total]; grind)
      have sum := Select.val_add_small (x := 1024) (by decide) (live.natBound (col := 144) (by decide))
      change (cell r.cur 276).val ≤ (readE B d traces (cell r.cur 93)).depth + 1024
      change (cell r.cur 144).val = (readE B d traces (cell r.cur 93)).depth at depth
      have lit : (1024 : F).val = 1024 := by decide
      omega

/-! ## Constructor walks -/

/-- The walk of one member's constructors within con-leche's fuel. -/
def MemberWalk (B : Bundle) (K : Block) (M : ConLeche.MemberShape) : Prop :=
  ∃ n, (∀ x ∈ M.ctors, ∀ crest, K.crest x = some crest → n ≤ ConLeche.whnfWalkFuel crest) ∧
    WalkAt B.source B.stage B.params B.view K.rows K.ctx n
      (.ctors [] [] (K.ctx.hiAt 0) K.levels K.params K.shape.memberNames K.holes M.ctors)

theorem mapM_own (own : K.Own) {M : ConLeche.MemberShape} (mem : M ∈ K.shape.members) :
    (M.ctors.map (·.1.name)).mapM K.table = some M.ctors := by
  have each := own M mem
  generalize M.ctors = xs at each
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, each x List.mem_cons_self,
      ih fun y h => each y (List.mem_cons_of_mem _ h)]
    rfl

theorem npRootWalk_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (fuel : checkRootFuel key = true)
    (inventory : checkRootWalk key = true) (reads : Outside events d traces block first B K)
    (walk : Walk events d traces block first B K) (own : K.Own) (openP : Openers K.params)
    (openH : Openers K.holes) {t : F} (sent : Unit events 297 [block, first, t]) :
    ∃ M, K.shape.members[t.val]? = some M ∧ MemberWalk B K M := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch inventory (by decide : 297 ≠ 2) sent
  simp only [rootWalkMembers, List.mem_singleton] at among
  subst among
  change [_, _, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl, rfl⟩ := payload
  obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
    (message := [c 86, c 100, c 187, c 170, c 238, c 139, c 136, c 158, c 149, c 164, c 152,
       c 155, c 161, c 167, c 196, c 215, c 133, c 206]) (by decide))
  obtain ⟨ps, holes, _, _, names, levels⟩ := reads.header (live.request (bus := 223)
    (message := [c 86, c 100, c 173, c 120, c 222, c 180, c 106, c 127, c 209, c 190, c 113,
       c 241, c 199, c 142]) (by decide))
  obtain ⟨M, member, named, count, _⟩ := reads.member (live.request (bus := 226)
    (message := [c 86, c 100, c 279, c 255, c 235, c 232, c 282, c 291]) (by decide))
  have list := reads.ctorList (live.request (bus := 252) (message := [c 255, c 232, c 93])
    (by decide)) M (List.mem_of_getElem? member) named count
  have bound := npRootFuel_of_request store checks fuel reads walk openP openH
    (live.request (bus := 296) (message := [c 86, c 100, c 279, k 0, c 229]) (by decide)) M member
  have empty : readA B d traces (cell r.cur 248) = [] :=
    readA_empty (array_empty store live (start := 248) (by decide) (by decide))
  have walked := walk.ctors (live.request (bus := 272)
    (message := [c 86, c 100, c 103, c 229, c 248, c 248, c 248, c 248, c 238 +ₑ c 245, c 209,
       c 173, c 241, c 120, c 93, k 0]) (by decide))
  simp only [total] at nP ps holes names levels member count list bound walked
  have base : (cell r.cur 238 + cell r.cur 245 : F).val = K.ctx.hiAt 0 :=
    root_base store live (start := 241) (by decide) (live.natBound (col := 238) (by decide)) nP names
  obtain ⟨L, table, walked⟩ := walked empty empty empty empty
  have zero : (0 : F).val = 0 := rfl
  rw [list, zero, List.drop_zero, mapM_own own (List.mem_of_getElem? member)] at table
  obtain rfl := Option.some.inj table
  rw [base, levels, ps, names, holes] at walked
  refine ⟨M, member, _, ?_, walked⟩
  intro x mem crest found
  obtain ⟨l, inside, rfl⟩ := List.getElem_of_mem mem
  exact bound l (Nat.zero_le _) _ (List.getElem?_eq_getElem inside) crest found

theorem npRootWalkAll_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (fuel : checkRootFuel key = true)
    (one : checkRootWalk key = true) (inventory : checkRootWalkAll key = true)
    (reads : Outside events d traces block first B K)
    (walk : Walk events d traces block first B K) (own : K.Own) (openP : Openers K.params)
    (openH : Openers K.holes) {t : F} (sent : Unit events 303 [block, first, t]) :
    ∀ l < t.val, ∃ M, K.shape.members[l]? = some M ∧ MemberWalk B K M := by
  induction rank : t.val using Nat.strong_induction_on generalizing t with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 303 ≠ 2) sent
    simp only [rootWalkAllMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl⟩ := payload
      subst rank
    · exact fun l h => absurd h (Nat.not_lt_zero _)
    · have small := live.natBound (col := 96) (by decide)
      obtain ⟨next, _⟩ := Select.next_index small
      have before := ih _ (show (cell r.cur 96).val < (1 + cell r.cur 96 : F).val by omega)
        (live.request (bus := 303) (message := [c 86, c 93, c 96]) (by decide)) rfl
      intro l inside
      rw [next] at inside
      rcases Nat.lt_succ_iff_lt_or_eq.mp inside with earlier | rfl
      · exact before l earlier
      exact npRootWalk_of_request store checks fuel one reads walk own openP openH
        (live.request (bus := 297) (message := [c 86, c 93, c 96]) (by decide))

/-! ## Constructor loops -/

/-- The declared field sites of one constructor. -/
def SitesAt (K : Block) (x : ConLeche.ConstantVal × Nat) : Prop :=
  ∃ crest fields rest fuel, K.crest x = some crest ∧
    ConLeche.openPisAtFvars x.2 crest (K.ctx.hiAt 0) = some (fields, rest) ∧
    ∀ (i : Nat) field, fields[i]? = some field →
      literalSite K.ctx fuel (K.ctx.hiAt 0 + i) field.fvarTypeD = true

/-- What the root loop checks of one constructor. -/
structure CtorOk (B : Bundle) (K : Block) (x : ConLeche.ConstantVal × Nat) : Prop where
  uniform : ConLeche.nestUniformOk K.ctx x.1 = true
  tele : RootTeleAt B.source B.stage B.params B.view K.rows K.ctx K.holes x
  sites : SitesAt K x

/-- The layouts which the root loop uses. -/
structure LoopChecks (key : OracleCircuit) : Prop where
  uniform : checkUniform key = true
  fields : checkFields key = true
  abs : checkAbsCtor key = true
  tele : checkRootTele key = true
  loop : checkRootLoop key = true

/-- Every NpRootLoop request has checked the constructors before `(t, j)`:
all those of the members below `t`, and those below `j` of member `t`. -/
theorem npRootLoop_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (layouts : LoopChecks key) (slots : Function.Injective d.slot)
    (reads : Outside events d traces block first B K)
    (walk : Walk events d traces block first B K) (own : K.Own) (openP : Openers K.params)
    (openH : Openers K.holes) {t j : F} (sent : Unit events 298 [block, first, t, j]) :
    (∀ l < t.val, ∃ M, K.shape.members[l]? = some M ∧ ∀ x ∈ M.ctors, CtorOk B K x) ∧
      ∀ i < j.val, ∃ M x, K.shape.members[t.val]? = some M ∧ M.ctors[i]? = some x ∧ CtorOk B K x := by
  induction outer : t.val using Nat.strong_induction_on generalizing t j with
  | ind _ ihT =>
  subst outer
  induction inner : j.val using Nat.strong_induction_on generalizing j with
  | ind _ ihJ =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch layouts.loop (by decide : 298 ≠ 2) sent
    simp only [rootLoopMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
      subst inner
    · exact ⟨fun l h => absurd h (Nat.not_lt_zero _), fun l h => absurd h (Nat.not_lt_zero _)⟩
    · have small := live.natBound (col := 280) (by decide)
      obtain ⟨next, _⟩ := Select.next_index small
      have before := ihJ _ (show (cell r.cur 280).val < (1 + cell r.cur 280 : F).val by omega)
        (live.request (bus := 298) (message := [c 86, c 144, c 335, c 280]) (by decide)) rfl
      refine ⟨before.1, fun i inside => ?_⟩
      rw [next] at inside
      rcases Nat.lt_succ_iff_lt_or_eq.mp inside with earlier | rfl
      · exact before.2 i earlier
      obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
        (message := [c 86, c 144, c 238, c 221, c 289, c 190, c 187, c 209, c 200, c 215, c 203,
          c 206, c 212, c 218, c 247, c 266, c 184, c 257]) (by decide))
      obtain ⟨ps, holes, _, _, names, levels⟩ := reads.header (live.request (bus := 223)
        (message := [c 86, c 144, c 224, c 171, c 273, c 231, c 157, c 178, c 260, c 241, c 164,
          c 292, c 250, c 193]) (by decide))
      obtain ⟨M, x, member, ctor, named, count, type⟩ := reads.ctor (live.request (bus := 227)
        (message := [c 86, c 144, c 335, c 280, c 102, c 299, c 126, c 135]) (by decide))
      have crest := walk.crest (live.request (bus := 289)
        (message := [c 86, c 144, c 292, c 260, c 224, c 171, c 135, c 93]) (by decide))
      obtain ⟨M₁, mem₁, x₁, ctor₁, named₁, uniform⟩ := npUniform_of_request store checks
        layouts.uniform slots reads (live.request (bus := 292) (message := [c 86, c 144, c 102])
          (by decide))
      obtain ⟨M₂, x₂, member₂, ctor₂, tele⟩ := npRootTele_of_request store checks layouts.fields
        layouts.abs layouts.tele reads walk openP openH
        (live.request (bus := 295) (message := [c 86, c 144, c 335, c 280]) (by decide))
      have opened := Tele.npOpen_of_request store checks.open_ checks.apart.infer.concat
        checks.apart.infer.one B.names (live.request (bus := 202)
          (message := [c 93, c 299, c 289 +ₑ c 296, c 150, c 302]) (by decide))
      have sites := walk.sites (live.request (bus := 280)
        (message := [c 86, c 144, c 150, c 147, k 0]) (by decide))
      simp only [total] at nP ps holes names levels member ctor named count type crest named₁
      simp only [total] at member₂ ctor₂ opened sites
      have base : (cell r.cur 289 + cell r.cur 296 : F).val = K.ctx.hiAt 0 :=
        root_base store live (start := 292) (by decide) (live.natBound (col := 289) (by decide)) nP
          names
      obtain rfl := Option.some.inj (member₂.symm.trans member)
      obtain rfl := Option.some.inj (ctor₂.symm.trans ctor)
      have same : x₁ = x₂ := by
        have left := own M₁ mem₁ x₁ ctor₁
        rw [named₁, ← named, own _ (List.mem_of_getElem? member) _ (List.mem_of_getElem? ctor)] at left
        exact (Option.some.inj left).symm
      have crest := crest (ps ▸ openP) (holes ▸ openH)
      rw [names, levels, ps, holes, type] at crest
      rw [base, ← count] at opened
      exact ⟨_, _, member, ctor, same ▸ uniform, tele, _, _, _, _, crest, opened,
        fun i field found => sites i (Nat.zero_le _) field found⟩
    · have small := live.natBound (col := 129) (by decide)
      obtain ⟨next, _⟩ := Select.next_index small
      have before := ihT _ (show (cell r.cur 129).val < (1 + cell r.cur 129 : F).val by omega)
        (live.request (bus := 298) (message := [c 86, c 93, c 129, c 96]) (by decide)) rfl
      obtain ⟨M, member, _, count, _⟩ := reads.member (live.request (bus := 226)
        (message := [c 86, c 93, c 129, c 105, c 102, c 99, c 132, c 141]) (by decide))
      have stop : cell r.cur 96 = cell r.cur 99 := live.column (rhs := c 99) (by decide)
      simp only [total] at before member count
      refine ⟨fun l inside => ?_, fun l h => absurd h (Nat.not_lt_zero _)⟩
      rw [next] at inside
      rcases Nat.lt_succ_iff_lt_or_eq.mp inside with earlier | rfl
      · exact before.1 l earlier
      refine ⟨M, member, fun x mem => ?_⟩
      obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨M', x, member', ctor, ok⟩ := before.2 i (by rw [stop, ← count]; exact inside)
      obtain rfl := Option.some.inj (member'.symm.trans member)
      exact Option.some.inj (ctor.symm.trans (List.getElem?_eq_getElem inside)) ▸ ok

/-! ## The root certificate -/

/-- The layouts which the root rule uses. -/
structure RootChecks (key : OracleCircuit) : Prop where
  loop : LoopChecks key
  holes : checkHoles key = true
  fuel : checkRootFuel key = true
  walk : checkRootWalk key = true
  walks : checkRootWalkAll key = true
  root : checkRoot key = true

/-- The root certificate of the block with its declared sites. -/
structure RootOk (B : Bundle) (K : Block) : Prop where
  cert : RootCertAt B.source B.stage B.params B.view K.rows K.shape K.ctx K.params K.holes
  sites : RootSites K.shape K.ctx K.holes
  params : Openers K.params
  holes : Openers K.holes

/-- Every NpRootOk request has the root certificate of the block. -/
theorem npRootOk_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (layouts : RootChecks key) (slots : Function.Injective d.slot)
    (reads : Outside events d traces block first B K)
    (walk : Walk events d traces block first B K) (own : K.Own)
    (sent : Unit events 300 [block, first]) : RootOk B K := by
  obtain ⟨m, among, r, live, payload⟩ :=
    provider_of_request store.batch layouts.root (by decide : 300 ≠ 2) sent
  simp only [rootMembers, List.mem_singleton] at among
  subst among
  change [_, _] = _ at payload
  simp only [total, List.cons.injEq, and_true] at payload
  obtain ⟨rfl, rfl⟩ := payload
  obtain ⟨nP, _⟩ := reads.counts (live.request (bus := 222)
    (message := [c 86, c 102, c 186, c 169, c 234, c 138, c 135, c 157, c 148, c 163, c 151,
       c 154, c 160, c 166, c 195, c 214, c 132, c 205]) (by decide))
  obtain ⟨ps, holes, _, _, names, _⟩ := reads.header (live.request (bus := 223)
    (message := [c 86, c 102, c 172, c 119, c 221, c 179, c 105, c 126, c 208, c 189, c 112,
       c 237, c 198, c 141]) (by decide))
  obtain ⟨M, member, _, _, type⟩ := reads.member (live.request (bus := 226)
    (message := [c 86, c 102, k 0, c 244, c 231, c 228, c 268, c 277]) (by decide))
  have opened := Tele.npOpen_of_request store checks.open_ checks.apart.infer.concat
    checks.apart.infer.one B.names (live.request (bus := 202)
      (message := [c 277, c 234, k 0, c 172, c 93]) (by decide))
  have each := npHoles_of_request store checks layouts.holes reads
    (live.request (bus := 299) (message := [c 86, c 102, c 241]) (by decide))
  have count : (readN B d traces (cell r.cur 237)).length = (cell r.cur 241).val ∧
      (cell r.cur 241).val < 2 ^ 28 := names_length store live (start := 237) (by decide)
  have width : (readA B d traces (cell r.cur 119)).length = (cell r.cur 123).val :=
    (Apart.array_length store live (start := 119) (by decide)).1
  have same : cell r.cur 123 = cell r.cur 241 := live.column (rhs := c 241) (by decide)
  simp only [total] at nP ps holes names member type opened each
  have total' : (cell r.cur 241).val = K.shape.members.length := by
    rw [← count.1, names]
    exact List.length_map _
  have size : K.holes.length = K.shape.members.length := by rw [← holes, width, same, total']
  rw [total'] at each
  change ConLeche.openPisAtFvars _ (readE B d traces (cell r.cur 277)) 0 =
    some (readA B d traces (cell r.cur 172), readE B d traces (cell r.cur 93)) at opened
  rw [type, ps, ← nP] at opened
  have openP : Openers K.params := openers_of_open _ _ _ opened
  have openH : Openers K.holes := openers_of_holes size each
  have walks := npRootWalkAll_of_request store checks layouts.fuel layouts.walk layouts.walks reads walk
    own openP openH (live.request (bus := 303) (message := [c 86, c 102, c 241]) (by decide))
  have loop := (npRootLoop_of_request store checks layouts.loop slots reads walk own openP openH
    (live.request (bus := 298) (message := [c 86, c 102, c 241, k 0]) (by decide))).1
  simp only [total, total'] at walks loop
  have ok : ∀ cs ∈ K.shape.memberCtors, ∀ x ∈ cs, CtorOk B K x := by
    intro cs mem x inside
    obtain ⟨M, among, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, small, rfl⟩ := List.getElem_of_mem among
    obtain ⟨M', member', good⟩ := loop l small
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem small).symm.trans member')
    exact good x inside
  refine ⟨⟨⟨M.cvT, _, ?_, opened⟩, nestHoles_of_each size each, fun cs mem x inside =>
    (ok cs mem x inside).uniform, ?_, fun cs mem x inside => (ok cs mem x inside).tele⟩,
    fun cs mem x inside => (ok cs mem x inside).sites, openP, openH⟩
  · change (K.shape.members.map (·.cvT)).head? = _
    rw [List.head?_eq_getElem?, List.getElem?_map]
    change (K.shape.members[0]?).map _ = _
    rw [show K.shape.members[0]? = some M from member]
    rfl
  · intro cs mem
    obtain ⟨M, among, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, small, rfl⟩ := List.getElem_of_mem among
    obtain ⟨M', member', good⟩ := walks l small
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem small).symm.trans member')
    exact good

end VLean.K.Nested.RootWalk
