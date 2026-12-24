import Proof.K.Nested.Walk.Literal

/-! The list walks of the walk family: NpFvbAll (bus 305), NpNotIn (bus 274),
NpProgScoped (bus 275), NpGrpNews (bus 277), NpGroupCtors (bus 287),
NpFrameMates (bus 288), NpFilterNe (bus 306) and NpGrpCheck (bus 276). -/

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

/-- A strict bound from its range-checked gap. -/
theorem lt_gap {x y : F} (small : x.val < 2 ^ 28) (gap : (-1 + y + x * (-1) : F).val < 2 ^ 28) :
    x.val < y.val := by
  have sum : (1 + x) + (-1 + y + x * (-1)) = y := by grind
  have value := congrArg Fin.val sum
  rw [Fin.val_add, (Select.next_index small).1, Nat.mod_eq_of_lt (by omega)] at value
  omega

theorem bit_and (a b : Bool) : Occur.bit a * Occur.bit b = Occur.bit (a && b) := by
  cases a <;> cases b <;> decide

/-- Every NpFvbAll request denotes the test whether the free variables of the
entries from its index on are below a bound. -/
theorem npFvbAll_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkFvbAll key = true) (look : Lookups events d traces B)
    {xs depth j res : F} (sent : Unit events 305 [xs, depth, j, res]) :
    res = Occur.bit (((readA B d traces xs).drop j.val).all fun x => decide (x.fvarB ≤ depth.val))
        := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j res with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 305 ≠ 2) sent
    simp only [fvbAllMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · rw [drop_end (length_at B store live 95).1 (show cell r.cur 89 = cell r.cur 99 from
        live.column (rhs := c 99) (by decide)), (show cell r.cur 92 = 1 from live.column (rhs := k
        1) (by decide))]
      rfl
    · have small := live.natBound (col := 98) (by decide)
      have deep := live.natBound (col := 95) (by decide)
      have entry := look.get (live.request (bus := 8) (message := [c 107, c 98, c 86]) (by decide))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 305) (message := [c 107, c
          95, k 1 +ₑ c 98, c 104]) (by decide)) rfl
      obtain ⟨_, bound, shallow⟩ := Apart.bounds_at (B := B) store live (start := 86) (by decide)
      have active : cell r.cur 9 = 1 := live.live
      have boolean := live.poly (e := c 114 *ₑ (k (-1) +ₑ c 114)) (by decide)
      have both := live.poly (e := .sub ((k 1 +ₑ c 114 *ₑ k (-1)) *ₑ c 104) (c 120)) (by decide)
      have same := live.column (col := 114) (rhs := c 115) (by decide)
      have result := (show cell r.cur 101 = cell r.cur 120 from live.column (rhs := c 120) (by
          decide))
      simp only [total] at entry rest boolean both same
      rw [drop_step entry small, List.all_cons, ← bit_and, ← rest, bound]
      rcases (babyBear_mul_eq_zero _ _).mp boolean with off | on'
      · have gap := live.bound (s := ⟨c 9 *ₑ (k 1 +ₑ c 115 *ₑ k (-1)), c 92 *ₑ k (-1) +ₑ c 95, 118,
          119⟩) (by decide) (by
          simp only [total, active, ← same, off]
          decide)
        have below := Select.index_past shallow (x := cell r.cur 92) (y := cell r.cur 95) (by
          simpa only [total, add_comm] using gap)
        rw [off] at both
        rw [decide_eq_true below, result]
        change _ = 1 * _
        grind
      · have on'' : cell r.cur 114 = 1 := by grind
        have gap := live.bound (s := ⟨c 9 *ₑ c 115, (k (-1) +ₑ c 92) +ₑ c 95 *ₑ k (-1), 116, 117⟩)
            (by decide) (by
          simp only [total, active, ← same, on'']
          decide)
        have above := lt_gap (y := cell r.cur 92) deep (by simpa only [total] using gap)
        rw [on''] at both
        rw [decide_eq_false (Nat.not_le.mpr above), result]
        change _ = 0 * _
        grind

/-- Every NpNotIn request denotes that the entries from its index on differ
from the key term. -/
theorem npNotIn_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkNotIn key = true) (look : Lookups events d traces B)
    {act kt j : F} (sent : Unit events 274 [block, first, act, kt, j]) :
    ∀ x ∈ (readA B d traces act).drop j.val, readE B d traces kt ≠ x := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 274 ≠ 2) sent
    simp only [notInMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · rw [drop_end (length_at B store live 86).1 (show cell r.cur 103 = cell r.cur 90 from
        live.column (rhs := c 90) (by decide))]
      simp
    · have small := live.natBound (col := 103) (by decide)
      have entry := look.get (live.request (bus := 8) (message := [c 86, c 103, c 115]) (by decide))
      have differ := look.neq (live.request (bus := 193) (message := [c 106, c 115]) (by decide))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 274) (message := [c 93, c
          100, c 86, c 106, k 1 +ₑ c 103]) (by decide)) rfl
      simp only [total] at entry differ rest
      rw [drop_step entry small]
      intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ne_of_beq_false differ
      · exact rest x later

/-- Every NpProgScoped request denotes the scope of the key arguments from its
index on. -/
theorem npProgScoped_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkProgScoped key = true) (look : Lookups events d traces B)
    {pK depth j : F} (sent : Unit events 275 [block, first, pK, depth, j]) :
    ∀ x ∈ (readA B d traces pK).drop j.val, ∀ a ∈ x.getAppArgs, ConLeche.Expr.WScoped depth.val a :=
        by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 275 ≠ 2) sent
    simp only [progScopedMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · rw [drop_end (length_at B store live 102).1 (show cell r.cur 99 = cell r.cur 106 from
        live.column (rhs := c 106) (by decide))]
      simp
    · have small := live.natBound (col := 115) (by decide)
      have entry := look.get (live.request (bus := 8) (message := [c 127, c 115, c 118]) (by
          decide))
      have spine := (look.spine (live.request (bus := 15) (message := [c 118, c 106, c 86]) (by
          decide))).2
      have here := look.wscA (live.request (bus := 189) (message := [c 86, c 100, k 0]) (by decide))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 275) (message := [c 93, c
          103, c 127, c 100, k 1 +ₑ c 115]) (by decide)) rfl
      simp only [total] at entry spine here rest
      rw [drop_step entry small]
      intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · rw [spine]
        exact here
      · exact rest x later

/-- Every NpGrpNews request denotes the key terms and the base entries of the
group members from its index on. The hole array is carried unchanged. -/
theorem npGrpNews_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkGrpNews key = true) (look : Lookups events d
        traces B)
    {hi us ds gN gT j keys holes bases : F}
    (sent : Unit events 277 [block, first, hi, us, ds, gN, gT, j, keys, holes, bases]) :
    readA B d traces keys = ((readNames B d traces gN).drop j.val).map (fun n =>
        ConLeche.Expr.mkAppN (.const n (readL B traces us)) (readA B d traces ds)) ∧
      readA B d traces bases = ((readNames B d traces gN).drop j.val).map fun _ => .bvar hi.val :=
          by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j keys bases with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 277 ≠ 2) sent
    simp only [grpNewsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · rw [drop_end (length_at B store live 110).2.1 (show cell r.cur 134 = cell r.cur 114 from
        live.column (rhs := c 114) (by decide))]
      exact ⟨(nil_at B store live 137).1, (nil_at B store live 86).1⟩
    · have small := live.natBound (col := 192) (by decide)
      have entry := look.getName (live.request (bus := 8) (message := [c 159, c 192, c 173]) (by
          decide))
      have member := (const_at B store live 173 116).2
      have head := Select.head_const (B := B) store live (start := 140) (slot := 116) (us := 239)
        (by decide) (by decide) (by decide) (by decide)
      have applied := look.apps (live.request (bus := 61) (message := [c 140, c 149, c 209]) (by
          decide))
      have base := bvar_at B store live 86 (c 182)
      have keys := (cons_at B store checks live 218 232 209 202 195).1
      have bases := (cons_at B store checks live 218 225 86 102 95).1
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 277) (message := [c 109, c
          156, c 182, c 239, c 149, c 159, c 166, k 1 +ₑ c 192, c 202, c 185, c 102]) (by decide))
          rfl
      simp only [total] at entry applied base rest
      rw [member] at entry
      rw [drop_step entry small, keys, bases, applied, head, base, rest.1, rest.2]
      exact ⟨rfl, rfl⟩

/-- Every NpGroupCtors request denotes con-leche's constructor list of the
containers from its index on. -/
theorem npGroupCtors_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (inventory : checkGroupCtors key = true) (look : Lookups events d traces B)
    (out : Outside events d traces block first B ctx table P)
    {nPc names i acc : F} (sent : Unit events 287 [block, first, nPc, names, i, acc]) :
    ConLeche.groupCtors ctx nPc.val ((readNames B d traces names).drop i.val) =
      some (readCtors table B d traces acc) := by
  induction rank : 2 ^ 28 - i.val using Nat.strong_induction_on generalizing i acc with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 287 ≠ 2) sent
    simp only [groupCtorsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · rw [drop_end (length_at B store live 109).2.1 (show cell r.cur 103 = cell r.cur 113 from
        live.column (rhs := c 113) (by decide)), readCtors, (nil_at B store live 86).2]
      rfl
    · have small := live.natBound (col := 127) (by decide)
      have entry := look.getName (live.request (bus := 8) (message := [c 143, c 127, c 157]) (by
          decide))
      have member := (const_at B store live 157 100).2
      have found := out.container (live.request (bus := 286) (message := [c 93, c 124, c 100, c 140,
          c 130]) (by decide))
      have joined := look.concatNames (live.request (bus := 60) (message := [c 130, c 150, c 86])
          (by decide))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 287) (message := [c 93, c
          124, c 137, c 143, k 1 +ₑ c 127, c 150]) (by decide)) rfl
      simp only [total] at entry found joined rest
      rw [member] at entry
      rw [(show cell r.cur 140 = cell r.cur 137 from live.column (rhs := c 137) (by
          decide))] at found
      rw [drop_step entry small, ConLeche.groupCtors, found]
      simp only [beq_self_eq_true, Bool.true_or, ite_true, rest, Option.map_some, readCtors, joined,
        List.map_append]
    · have small := live.natBound (col := 127) (by decide)
      have entry := look.getName (live.request (bus := 8) (message := [c 143, c 127, c 157]) (by
          decide))
      have member := (const_at B store live 157 100).2
      have found := out.container (live.request (bus := 286) (message := [c 93, c 124, c 100, c 140,
          c 130]) (by decide))
      have joined := look.concatNames (live.request (bus := 60) (message := [c 130, c 150, c 86])
          (by decide))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 287) (message := [c 93, c
          124, c 137, c 143, k 1 +ₑ c 127, c 150]) (by decide)) rfl
      have none' := (nil_at B store live 130).2
      simp only [total] at entry found joined rest
      rw [member] at entry
      rw [drop_step entry small, ConLeche.groupCtors, found]
      simp only [List.isEmpty_nil, List.map_nil, Bool.or_true, ite_true, rest, Option.map_some,
          readCtors,
        joined, none', List.nil_append]

/-- Every NpFrameMates request denotes a state of core's `eraseDups` loop over
the recorded block. -/
theorem npFrameMates_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkMates key = true) (look : Lookups events d traces
        B)
    {i all j acc : F} (sent : Unit events 288 [block, first, i, all, j, acc]) :
    (readNames B d traces all).eraseDups =
      List.eraseDupsBy.loop (· == ·) ((readNames B d traces all).drop j.val)
        (readNames B d traces acc) := by
  induction rank : j.val using Nat.strong_induction_on generalizing j acc with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 288 ≠ 2) sent
    simp only [matesMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · rw [(nil_at B store live 86).2]
      rfl
    · have small := live.natBound (col := 141) (by decide)
      have before := ih _ (by rw [(Select.next_index small).1]; exact Nat.lt_succ_self _)
        (live.request (bus := 288) (message := [c 107, c 138, c 114, c 100, c 141, c 86]) (by
            decide)) rfl
      have entry := look.getName (live.request (bus := 8) (message := [c 100, c 141, c 182]) (by
          decide))
      have member := (const_at B store live 182 151).2
      have new := bit_false (look.member (live.request (bus := 46) (message := [c 151, c 86, k 0])
          (by decide)))
      have built := (cons_at B store checks live 144 175 182 86 93).2
      simp only [total] at before entry new
      rw [member] at entry built
      rw [before, drop_step entry small, built, List.eraseDupsBy.loop, List.any_beq, new]
    · have small := live.natBound (col := 134) (by decide)
      have before := ih _ (by rw [(Select.next_index small).1]; exact Nat.lt_succ_self _)
        (live.request (bus := 288) (message := [c 100, c 131, c 107, c 93, c 134, c 86]) (by
            decide)) rfl
      have entry := look.getName (live.request (bus := 8) (message := [c 93, c 134, c 161]) (by
          decide))
      have member := (const_at B store live 161 137).2
      have old := bit_true (look.member (live.request (bus := 46) (message := [c 137, c 86, k 1])
          (by decide)))
      simp only [total] at before entry old
      rw [member] at entry
      rw [before, drop_step entry small, List.eraseDupsBy.loop, List.any_beq, old]

/-- Every NpFilterNe request denotes the names from its index on without the
container. -/
theorem npFilterNe_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkFilterNe key = true) (look : Lookups events d
        traces B)
    {xs i j out' : F} (sent : Unit events 306 [xs, i, j, out']) :
    ((readNames B d traces xs).drop j.val).filter (· != name d i) = readNames B d traces out' := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j out' with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 306 ≠ 2) sent
    simp only [filterNeMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · rw [drop_end (length_at B store live 120).2.1 (show cell r.cur 110 = cell r.cur 124 from
        live.column (rhs := c 124) (by decide)), (nil_at B store live 113).2]
      rfl
    · have small := live.natBound (col := 110) (by decide)
      have entry := look.getName (live.request (bus := 8) (message := [c 174, c 110, c 165]) (by
          decide))
      have member := (const_at B store live 165 134).2
      have differ := Replace.reject_of_live live (bit := 181)
        (value := c 86 *ₑ k (-1) +ₑ c 134) (by decide)
      have built := (cons_at B store checks live 113 158 165 127 120).2
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 306) (message := [c 174, c
          86, k 1 +ₑ c 110, c 127]) (by decide)) rfl
      simp only [total] at entry rest differ
      rw [member] at entry built
      have ne : name d (cell r.cur 134) ≠ name d (cell r.cur 86) := by
        intro same
        apply differ
        rw [Select.name_injective look.slots same]
        grind
      rw [drop_step entry small, List.filter_cons_of_pos (by simpa using ne), rest, built]
    · have small := live.natBound (col := 110) (by decide)
      have entry := look.getName (live.request (bus := 8) (message := [c 160, c 110, c 151]) (by
          decide))
      have member := (const_at B store live 151 127).2
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 306) (message := [c 160, c
          86, k 1 +ₑ c 110, c 120]) (by decide)) rfl
      simp only [total] at entry rest
      rw [member, (show cell r.cur 127 = cell r.cur 86 from live.column (rhs := c 86) (by
          decide))] at entry
      rw [drop_step entry small, List.filter_cons_of_neg (by simp), rest, (show cell r.cur 113 =
          cell r.cur 120 from live.column (rhs := c 120) (by decide))]

/-- One member of a frame's group: its instantiated former, its typed key and,
past the head, its place in the head's recorded block. -/
def MemberAt (B : Bundle) (ctx : ConLeche.NestCtx) (hi : Nat) (names : List ConLeche.Name)
    (types : List ConLeche.Expr) (us : List ConLeche.Level) (ds : List ConLeche.Expr) (q : Nat) :
        Prop :=
  ∃ n ty, names[q]? = some n ∧ types[q]? = some ty ∧ (∃ nI, InstLit ctx hi ⟨n, us, ds⟩ nI ty) ∧
    KeyAt B.source B.stage B.params B.view ctx hi n us ds ∧
    (0 < q → ∃ h, names[0]? = some h ∧ (ConLeche.nestBlockOf ctx h).contains n = true)

/-- Every NpGrpCheck request denotes the side conditions of a frame for the
group members from its index on. -/
theorem npGrpCheck_of_request
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checks : HelperChecks key) (inventory : checkGrpCheck key = true)
    (formers : checkInstLit key = true) (binders : checkInstBind key = true)
    (typed : checkKeyAt key = true) (look : Lookups events d traces B)
    (out : Outside events d traces block first B ctx table P)
    {hi us ds gN gT j : F} (sent : Unit events 276 [block, first, hi, us, ds, gN, gT, j]) :
    ((readNames B d traces gN).drop j.val).Nodup ∧
      ∀ q, j.val ≤ q → q < (readNames B d traces gN).length →
        MemberAt B ctx hi.val (readNames B d traces gN) (readA B d traces gT) (readL B traces us)
          (readA B d traces ds) q := by
  induction rank : 2 ^ 28 - j.val using Nat.strong_induction_on generalizing j with
  | ind _ ih =>
    obtain ⟨m, among, r, live, payload⟩ :=
      provider_of_request store.batch inventory (by decide : 276 ≠ 2) sent
    simp only [grpCheckMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _, _] = _ at payload
      simp only [total, List.cons.injEq, and_true] at payload
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := payload
      subst rank
    · have length : (readNames B d traces (cell r.cur 103)).length = (cell r.cur 107).val :=
        (length_at B store live 103).2.1
      rw [drop_end length (show cell r.cur 120 = cell r.cur 107 from live.column (rhs := c 107) (by
          decide))]
      refine ⟨List.nodup_nil, fun q above inside => ?_⟩
      rw [(show cell r.cur 120 = cell r.cur 107 from live.column (rhs := c 107) (by
          decide))] at above
      omega
    · have small := live.natBound (col := 153) (by decide)
      have entry := look.getName (live.request (bus := 8) (message := [c 127, c 153, c 141]) (by
          decide))
      have member := (const_at B store live 141 93).2
      have type := look.get (live.request (bus := 8) (message := [c 134, c 153, c 159]) (by decide))
      have later := look.dropNames (live.request (bus := 198) (message := [c 127, k 1 +ₑ c 153, c
          168]) (by decide))
      have fresh := bit_false (look.member (live.request (bus := 46) (message := [c 93, c 168, k 0])
          (by decide)))
      have former := npInstLit_of_request store formers binders look out (live.request (bus := 281)
          (message := [c 86, c 124, c 150, c 93, c 175, c 117, c 156, c 159]) (by decide))
      have family := npKeyAt_of_request store checks typed look out (live.request (bus := 283)
          (message := [c 86, c 124, c 150, c 93, c 175, c 117]) (by decide))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 276) (message := [c 86, c
          124, c 150, c 175, c 117, c 127, c 134, k 1 +ₑ c 153]) (by decide)) rfl
      have place : 0 < (cell r.cur 153).val → ∃ h, (readNames B d traces (cell r.cur 127))[0]? =
          some h ∧
          (ConLeche.nestBlockOf ctx h).contains (name d (cell r.cur 93)) = true := by
        have zero : cell r.cur 153 = 0 := live.poly (e := c 153) (by decide)
        rw [zero]
        exact fun above => absurd above (Nat.lt_irrefl 0)
      simp only [total] at entry type later fresh former family rest place
      rw [member] at entry
      rw [later] at fresh
      refine ⟨?_, from_index small (fun _ => ⟨_, _, entry, type, ⟨_, former⟩, family, place⟩)
          rest.2⟩
      rw [drop_step entry small, List.nodup_cons]
      exact ⟨by simpa using fresh, rest.1⟩
    · have small := live.natBound (col := 193) (by decide)
      have entry := look.getName (live.request (bus := 8) (message := [c 143, c 193, c 157]) (by
          decide))
      have member := (const_at B store live 157 100).2
      have type := look.get (live.request (bus := 8) (message := [c 150, c 193, c 199]) (by decide))
      have later := look.dropNames (live.request (bus := 198) (message := [c 143, k 1 +ₑ c 193, c
          208]) (by decide))
      have fresh := bit_false (look.member (live.request (bus := 46) (message := [c 100, c 208, k
          0]) (by decide)))
      have former := npInstLit_of_request store formers binders look out (live.request (bus := 281)
          (message := [c 93, c 131, c 190, c 100, c 215, c 124, c 196, c 199]) (by decide))
      have family := npKeyAt_of_request store checks typed look out (live.request (bus := 283)
          (message := [c 93, c 131, c 190, c 100, c 215, c 124]) (by decide))
      have rest := ih _ (Select.next_index small).2 (live.request (bus := 276) (message := [c 93, c
          131, c 190, c 215, c 124, c 143, c 150, k 1 +ₑ c 193]) (by decide)) rfl
      have place : 0 < (cell r.cur 193).val → ∃ h, (readNames B d traces (cell r.cur 143))[0]? =
          some h ∧
          (ConLeche.nestBlockOf ctx h).contains (name d (cell r.cur 100)) = true := by
        intro _
        have head := look.getName (live.request (bus := 8) (message := [c 143, k 0, c 134]) (by
            decide))
        have named := (const_at B store live 134 166).2
        obtain ⟨cv, caps, found, _, _, _, _, all⟩ := out.family (live.request (bus := 241) (message
            := [c 93, c 131, k 0, c 166, c 221, c 237, c 234, c 231, c 86, c 224]) (by decide))
        have inside := bit_true (look.member (live.request (bus := 46) (message := [c 100, c 86, k
            1]) (by decide)))
        simp only [total] at head found all inside
        rw [named] at head
        refine ⟨_, head, ?_⟩
        simp only [ConLeche.nestBlockOf, found, all]
        exact inside
      simp only [total] at entry type later fresh former family rest place
      rw [member] at entry
      rw [later] at fresh
      refine ⟨?_, from_index small (fun _ => ⟨_, _, entry, type, ⟨_, former⟩, family, place⟩)
          rest.2⟩
      rw [drop_step entry small, List.nodup_cons]
      exact ⟨by simpa using fresh, rest.1⟩

end VLean.K.Nested.Walk
