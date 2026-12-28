import Proof.K.AxiomSets.Prior.Nested.View
import Proof.K.Nested.Formation.Certificate

/-! The terms that a nested certificate types. The gates of a certified header
row release three closed loops: over the members (bus 414), over the
constructors (bus 415), and over the recursors with their rules (bus 384).
Each step of a loop reads one entry of the header tables and requests the
inference of its type, or of the right side of its rule, on bus 253. The
types of members and constructors enter with instantiated universe parameters. -/

set_option autoImplicit false
set_option maxRecDepth 4096
namespace VLean.K.AxiomSets.Prior.Nested
open Swirl Expressions Core.Families Core.Families.Nested
open Judgment.Normal (Active provider_of_request)
open K.Nested
open K.Nested.Header (Row Recovers hdr MemData CtorData RecData RuleData)
open K.Nested.Infer (Unit)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {j : Nat} {H : Header.Tables} {b first : F}

/-- The certificate requests the inference of the term `e` at depth zero. -/
def Inferred (events : List Event) (b first e : F) : Prop :=
  ∃ stage h ty, Unit events 253 [b, first, stage, h, 0, e, ty]

/-! ## The loops -/

/-- The loop over the members requests the check of each member. -/
theorem members_loop (batch : Batch key params pvs heights traces events)
    (checked : SealMembers.checkInventory key = true) {n : F} (sent : Unit events 414 [b, first, n]) :
    ∀ s : F, s.val < n.val → Unit events 403 [b, first, s] := by
  induction size : n.val using Nat.strong_induction_on generalizing n with
  | ind _ ih =>
    obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
      (SealMembers.checkedBus checked (bus := 414) (rows := SealMembers.membersMembers)
        (by simp [SealMembers.buses])) (by decide) sent
    simp only [SealMembers.membersMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
      subst size
      intro s lt
    · exact (Nat.not_lt_zero _ lt).elim
    · have next := valAddOne (live.natBound (col := 66) (by decide))
      rw [next] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
      · exact ih _ (by rw [next]; exact Nat.lt_succ_self _)
          (live.request (bus := 414) (message := [c 56, c 63, c 66]) (by decide)) rfl s below
      · rw [Fin.ext same]
        exact live.request (bus := 403) (message := [c 56, c 63, c 66]) (by decide)

/-- The loop over the constructors requests the check of all constructors of
each earlier member, up to the count of its entry. -/
theorem ctors_loop (batch : Batch key params pvs heights traces events)
    (checked : SealMembers.checkInventory key = true) {t n : F}
    (sent : Unit events 415 [b, first, t, n]) :
    (∀ s : F, s.val < t.val → ∃ slot ni count ty tyR,
      Unit events 226 [b, first, s, slot, ni, count, ty, tyR] ∧
        ∀ l : F, l.val < count.val → Unit events 405 [b, first, s, l]) ∧
      ∀ l : F, l.val < n.val → Unit events 405 [b, first, t, l] := by
  induction outer : t.val using Nat.strong_induction_on generalizing t n with
  | ind _ earlier =>
    induction inner : n.val using Nat.strong_induction_on generalizing n with
    | ind _ ih =>
      obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
        (SealMembers.checkedBus checked (bus := 415) (rows := SealMembers.ctorsMembers)
          (by simp [SealMembers.buses])) (by decide) sent
      simp only [SealMembers.ctorsMembers, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl
      all_goals
        change [_, _, _, _] = _ at message
        simp only [total, List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl⟩ := message
        subst outer inner
      · exact ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
      · have next := valAddOne (live.natBound (col := 37) (by decide))
        have before := ih _ (by rw [next]; exact Nat.lt_succ_self _)
          (live.request (bus := 415) (message := [c 27, c 34, c 40, c 37]) (by decide)) rfl
        refine ⟨before.1, fun l lt => ?_⟩
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
        · exact before.2 l below
        · rw [Fin.ext same]
          exact live.request (bus := 405) (message := [c 27, c 34, c 40, c 37]) (by decide)
      · have next := valAddOne (live.natBound (col := 96) (by decide))
        have before := earlier _ (by rw [next]; exact Nat.lt_succ_self _)
          (live.request (bus := 415) (message := [c 56, c 63, c 96, c 66]) (by decide)) rfl
        refine ⟨fun s lt => ?_, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
        · exact before.1 s below
        · rw [Fin.ext same]
          exact ⟨_, _, _, _, _, live.request (bus := 226)
            (message := [c 56, c 63, c 96, c 72, c 69, c 66, c 99, c 108]) (by decide), before.2⟩

/-- The loop over the recursors requests the check of each earlier recursor and
of all its rules, up to the count of its entry. -/
theorem recs_loop (batch : Batch key params pvs heights traces events)
    (checked : Recursor.checkInventory key = true) {t n : F}
    (sent : Unit events 383 [b, first, t, n]) :
    (∀ s : F, s.val < t.val → Unit events 374 [b, first, s] ∧ ∃ slot ni tgt count ty cls gty,
      Unit events 228 [b, first, s, slot, ni, tgt, count, ty, cls, gty] ∧
        ∀ l : F, l.val < count.val → Unit events 375 [b, first, s, l]) ∧
      ∀ l : F, l.val < n.val → Unit events 375 [b, first, t, l] := by
  induction outer : t.val using Nat.strong_induction_on generalizing t n with
  | ind _ earlier =>
    induction inner : n.val using Nat.strong_induction_on generalizing n with
    | ind _ ih =>
      obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
        (Recursor.checkedBus checked (bus := 383) (rows := Recursor.stepMembers)
          (by simp [Recursor.buses])) (by decide) sent
      simp only [Recursor.stepMembers, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl
      all_goals
        change [_, _, _, _] = _ at message
        simp only [total, List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl⟩ := message
        subst outer inner
      · exact ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
      · have next := valAddOne (live.natBound (col := 37) (by decide))
        have before := ih _ (by rw [next]; exact Nat.lt_succ_self _)
          (live.request (bus := 383) (message := [c 27, c 34, c 40, c 37]) (by decide)) rfl
        refine ⟨before.1, fun l lt => ?_⟩
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
        · exact before.2 l below
        · rw [Fin.ext same]
          exact live.request (bus := 375) (message := [c 27, c 34, c 40, c 37]) (by decide)
      · have next := valAddOne (live.natBound (col := 58) (by decide))
        have before := earlier _ (by rw [next]; exact Nat.lt_succ_self _)
          (live.request (bus := 383) (message := [c 27, c 37, c 58, c 49]) (by decide)) rfl
        have stop : cell f.cur 49 = cell f.cur 55 := live.column (col := 49) (rhs := c 55) (by decide)
        refine ⟨fun s lt => ?_, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
        · exact before.1 s below
        · rw [Fin.ext same]
          refine ⟨live.request (bus := 374) (message := [c 27, c 37, c 58]) (by decide),
            _, _, _, _, _, _, _, live.request (bus := 228)
              (message := [c 27, c 37, c 58, c 61, c 52, c 85, c 55, c 88, c 34, c 40]) (by decide), ?_⟩
          intro l lt
          refine before.2 l ?_
          simp only [total] at lt ⊢
          rw [stop]
          exact lt

/-! ## The entries of the tables -/

section Entries
variable (batch : Batch key params pvs heights traces events) (header : Header.checkInventory key = true)
  (row : Row key params pvs traces events hdr j r) (base : Recovers key params pvs traces events r H)
include batch header row base

/-- The instantiated type of each member is inferred. -/
theorem member_inferred (checked : SealMembers.checkInventory key = true) (gates : Gates.Released events r)
    {i : F} {x : MemData} (at_ : H.members[i.val]? = some x) :
    Inferred events (cell r.cur 56) (cell r.cur 80) x.typeR := by
  have lt : i.val < (cell r.cur 99).val := base.members_length ▸ (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
    (SealMembers.checkedBus checked (bus := 403) (rows := SealMembers.memberMembers)
      (by simp [SealMembers.buses])) (by decide) (members_loop batch checked gates.members i lt)
  obtain rfl := List.mem_singleton.mp among
  change [_, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨block, start, rfl⟩ := message
  have read := live.request (bus := 226)
    (message := [c 56, c 77, c 342, c 295, c 166, c 163, c 368, c 377]) (by decide)
  have typed := live.request (bus := 253) (message := [c 56, c 77, k 0, c 386, k 0, c 377, c 389]) (by decide)
  simp only [List.map_cons, List.map_nil, total, block, start] at read typed
  obtain ⟨y, hit, _, _, _, _, type⟩ := base.member_read batch header row read
  obtain rfl := Option.some.inj (at_.symm.trans hit)
  exact ⟨_, _, _, type ▸ typed⟩

/-- The instantiated type of each constructor is inferred. -/
theorem ctor_inferred (checked : SealMembers.checkInventory key = true) (gates : Gates.Released events r)
    {i n : F} {x : MemData} {y : CtorData} (at_ : H.members[i.val]? = some x)
    (ctorAt : x.ctors[n.val]? = some y) :
    Inferred events (cell r.cur 56) (cell r.cur 80) y.typeR := by
  have lt : i.val < (cell r.cur 99).val := base.members_length ▸ (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨_, _, count, _, _, entry, all⟩ := (ctors_loop batch checked gates.ctors).1 i lt
  obtain ⟨x', hit, _, _, len, _⟩ := base.member_read batch header row entry
  obtain rfl := Option.some.inj (at_.symm.trans hit)
  obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
    (SealMembers.checkedBus checked (bus := 405) (rows := SealMembers.ctorMembers)
      (by simp [SealMembers.buses])) (by decide) (all n (len ▸ (List.getElem?_eq_some_iff.mp ctorAt).1))
  obtain rfl := List.mem_singleton.mp among
  change [_, _, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨block, start, rfl, rfl⟩ := message
  have read := live.request (bus := 227)
    (message := [c 56, c 119, c 398, c 163, c 70, c 195, c 94, c 103]) (by decide)
  have typed := live.request (bus := 253) (message := [c 56, c 119, k 1, c 426, k 0, c 103, c 429]) (by decide)
  simp only [List.map_cons, List.map_nil, total, block, start] at read typed
  obtain ⟨x', y', hit, ctorHit, _, _, _, type⟩ := base.ctor_read batch header row read
  obtain rfl := Option.some.inj (at_.symm.trans hit)
  obtain rfl := Option.some.inj (ctorAt.symm.trans ctorHit)
  exact ⟨_, _, _, type ▸ typed⟩

/-- The checks of a recursor and of its rules are requested. -/
theorem recursor_checked (checked : Recursor.checkInventory key = true) (gates : Gates.Released events r)
    {i : F} {x : RecData} (at_ : H.recs[i.val]? = some x) :
    Unit events 374 [cell r.cur 56, cell r.cur 80, i] ∧
      ∀ l : F, l.val < x.rules.length → Unit events 375 [cell r.cur 56, cell r.cur 80, i, l] := by
  have lt : i.val < (cell r.cur 124).val := base.recs_length ▸ (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
    (Recursor.checkedBus checked (bus := 384) (rows := Recursor.doneMembers)
      (by simp [Recursor.buses])) (by decide) gates.recs
  obtain rfl := List.mem_singleton.mp among
  change [_, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨block, start⟩ := message
  have scalar := live.request (bus := 222)
    (message := [c 27, c 34, c 73, c 70, c 55, c 43, c 40, c 58, c 46, c 64, c 49, c 52, c 61, c 67,
      c 76, c 82, c 37, c 79]) (by decide)
  have loop := live.request (bus := 383) (message := [c 27, c 34, c 58, k 0]) (by decide)
  have same := Header.header_read batch header row scalar start
  simp only [hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at same
  have count : cell f.cur 58 = cell r.cur 124 := same.2.2.2.2.2.2.2.1
  simp only [List.map_cons, List.map_nil, total, block, start, count] at loop
  obtain ⟨own, _, _, _, count, _, _, _, entry, all⟩ := (recs_loop batch checked loop).1 i lt
  obtain ⟨x', hit, _, _, _, len, _⟩ := base.rec_read batch header row entry
  obtain rfl := Option.some.inj (at_.symm.trans hit)
  exact ⟨own, fun l lt => all l (len ▸ lt)⟩

/-- The type of each recursor is inferred. -/
theorem recursor_inferred (checked : Recursor.checkInventory key = true) (gates : Gates.Released events r)
    {i : F} {x : RecData} (at_ : H.recs[i.val]? = some x) :
    Inferred events (cell r.cur 56) (cell r.cur 80) x.type := by
  obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
    (Recursor.checkedBus checked (bus := 374) (rows := Recursor.recMembers)
      (by simp [Recursor.buses])) (by decide) (recursor_checked batch header row base checked gates at_).1
  have case_ {sel : Nat} {q : Recursor.Case} {same : Bool}
      (live : Active params events (Recursor.recRow sel q same) f)
      (message : [cell f.cur 27, cell f.cur 95, cell f.cur (189 + q.shift)] =
        [cell r.cur 56, cell r.cur 80, i]) : Inferred events (cell r.cur 56) (cell r.cur 80) x.type := by
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨block, start, rfl⟩ := message
    have ask {bus : Nat} {msg : List Swirl.Expr}
        (mem : LevelNorm.need sel bus msg ∈ Recursor.recReads sel q.shift) :
        Unit events bus (msg.map (total params f)) :=
      live.request (List.mem_append_left _ (List.mem_append_left _ mem))
    have read := ask (bus := 228) (msg := [c 27, c 95, c (189 + q.shift), c (192 + q.shift),
      c (183 + q.shift), c (216 + q.shift), c (186 + q.shift), c (219 + q.shift), c 92, c 110])
      (by simp [Recursor.recReads])
    have typed := ask (bus := 253) (msg := [c 27, c 95, k 3, c 171, k 0, c (219 + q.shift), c 174])
      (by simp [Recursor.recReads])
    simp only [List.map_cons, List.map_nil, total, block, start] at read typed
    obtain ⟨y, hit, _, _, _, _, type, _⟩ := base.rec_read batch header row read
    obtain rfl := Option.some.inj (at_.symm.trans hit)
    exact ⟨_, _, _, type ▸ typed⟩
  simp only [Recursor.recMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact case_ live message

/-- The right side of each rule is inferred. It is the generated term, or
the row of bus 381 compares it with the generated term. -/
theorem rule_inferred (checked : Recursor.checkInventory key = true) (gates : Gates.Released events r)
    {i n : F} {x : RecData} {y : RuleData} (at_ : H.recs[i.val]? = some x)
    (ruleAt : x.rules[n.val]? = some y) :
    Inferred events (cell r.cur 56) (cell r.cur 80) y.rhs := by
  obtain ⟨m, among, f, live, message⟩ := provider_of_request batch
    (Recursor.checkedBus checked (bus := 375) (rows := Recursor.ruleMembers)
      (by simp [Recursor.buses])) (by decide)
    ((recursor_checked batch header row base checked gates at_).2 n (List.getElem?_eq_some_iff.mp ruleAt).1)
  simp only [Recursor.ruleMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _, _] = _ at message
    simp only [total, List.cons.injEq, and_true] at message
    obtain ⟨block, start, rfl, rfl⟩ := message
  · have read := live.request (bus := 229)
      (message := [c 108, c 142, c 248, c 236, c 118, c 245, c 274, c 154]) (by decide)
    have typed := live.request (bus := 253)
      (message := [c 108, c 142, k 4, c 224, k 0, c 154, c 227]) (by decide)
    have same := live.column (col := 274) (rhs := c 154) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, start] at read typed same
    obtain ⟨x', y', hit, ruleHit, _, _, rhs, _⟩ := base.rule_read batch header row read
    obtain rfl := Option.some.inj (at_.symm.trans hit)
    obtain rfl := Option.some.inj (ruleAt.symm.trans ruleHit)
    exact ⟨_, _, _, (rhs.trans same) ▸ typed⟩
  · have compared := live.request (bus := 381) (message := [c 108, c 142, c 248, c 236]) (by decide)
    obtain ⟨m, among, g, live, message⟩ := provider_of_request batch
      (Recursor.checkedBus checked (bus := 381) (rows := Recursor.agreeMembers)
        (by simp [Recursor.buses])) (by decide) compared
    obtain rfl := List.mem_singleton.mp among
    change [_, _, _, _] = [_, _, _, _] at message
    simp only [total, block, start, List.cons.injEq, and_true] at message
    obtain ⟨block, start, recursor, rule⟩ := message
    have read := live.request (bus := 229)
      (message := [c 27, c 58, c 140, c 134, c 34, c 137, c 143, c 61]) (by decide)
    have typed := live.request (bus := 253)
      (message := [c 27, c 58, k 4, c 70, k 0, c 143, c 161]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, start, recursor, rule] at read typed
    obtain ⟨x', y', hit, ruleHit, _, _, rhs, _⟩ := base.rule_read batch header row read
    obtain rfl := Option.some.inj (at_.symm.trans hit)
    obtain rfl := Option.some.inj (ruleAt.symm.trans ruleHit)
    exact ⟨_, _, _, rhs ▸ typed⟩

end Entries

end VLean.K.AxiomSets.Prior.Nested
