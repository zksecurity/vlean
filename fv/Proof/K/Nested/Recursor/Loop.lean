import Proof.K.Nested.Recursor.Record

/-! NpRecsStep and NpRecsDone: the loop over the stream recursors and their
rules. A closed loop holds a unit NpRecOk request for every recursor and a unit
NpRuleOk request for every one of its rules. Keeping requests here, rather than
their meanings, lets the scope of all generated types be read before any
judgment at the last view. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (provider_of_request)
open Typing (Request GeneratedScope)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}

/-- The requests for one finished recursor: its own and one for each rule. -/
def Finished (events : List Event) (b first : F) (p : PublicBlock) (w : RelaxedWitness)
    (r : F) : Prop :=
  Request events 374 [b, first, r] ∧
    ∃ rc gens, p.recursors[r.val]? = some rc ∧ w.gens[r.val]? = some gens ∧
      gens.length = rc.rules.length ∧ rc.rules.length < 2013265921 ∧
      ∀ j : F, j.val < rc.rules.length → Request events 375 [b, first, r, j]

/-- `NpRecsStep(r, j)`: the recursors below `r` are finished, and the first `j`
rules of `r` are checked. -/
def LoopState (events : List Event) (b first : F) (p : PublicBlock) (w : RelaxedWitness)
    (r j : F) : Prop :=
  (∀ s : F, s.val < r.val → Finished events b first p w s) ∧
    ∀ l : F, l.val < j.val → Request events 375 [b, first, r, l]

theorem npRecsStep_of_request (set : Setting key params pvs heights traces events d b first p w)
    {r j : F} (sent : Request events 383 [b, first, r, j]) : LoopState events b first p w r j := by
  induction outer : r.val using Nat.strong_induction_on generalizing r j with
  | ind _ earlier =>
    induction inner : j.val using Nat.strong_induction_on generalizing j with
    | ind _ ih =>
      obtain ⟨m, among, row, live, message⟩ :=
        provider_of_request set.store.batch (checkedBus set.checked (bus := 383) (rows := stepMembers)
          (by simp [buses])) (by decide) sent
      simp only [stepMembers, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl
      all_goals
        change [_, _, _, _] = _ at message
        simp only [total, List.cons.injEq, and_true] at message
        obtain ⟨rfl, rfl, rfl, rfl⟩ := message
        subst outer inner
      · exact ⟨fun _ lt => (Nat.not_lt_zero _ lt).elim, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
      · have next := valAddOne (live.natBound (col := 37) (by decide))
        have before := ih _ (by omega : (cell row.cur 37).val < _)
          (live.request (bus := 383) (message := [c 27, c 34, c 40, c 37]) (by decide)) rfl
        refine ⟨before.1, fun l lt => ?_⟩
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
        · exact before.2 l below
        · rw [Fin.ext same]
          exact live.request (bus := 375) (message := [c 27, c 34, c 40, c 37]) (by decide)
      · have next := valAddOne (live.natBound (col := 58) (by decide))
        have before := earlier _ (by omega : (cell row.cur 58).val < _)
          (live.request (bus := 383) (message := [c 27, c 37, c 58, c 49]) (by decide)) rfl
        obtain ⟨rc, gens, atRec, _, _, count, _, _, atGens, width⟩ := set.entries.recursors (live.request (bus := 228)
          (message := [c 27, c 37, c 58, c 61, c 52, c 85, c 55, c 88, c 34, c 40]) (by decide))
        have stop : cell row.cur 49 = cell row.cur 55 :=
          live.column (col := 49) (rhs := c 55) (by decide)
        refine ⟨fun s lt => ?_, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
        rw [next] at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with below | same
        · exact before.1 s below
        · rw [Fin.ext same]
          refine ⟨live.request (bus := 374) (message := [c 27, c 37, c 58]) (by decide), rc, gens, atRec, atGens,
            width.trans count.symm, by rw [count]; exact Fin.isLt _, ?_⟩
          intro l lt
          rw [count] at lt
          exact before.2 l (by change l.val < (cell row.cur 49).val; rw [stop]; exact lt)

/-- A unit NpRecsDone request finishes every stream recursor. -/
theorem npRecsDone_of_request (set : Setting key params pvs heights traces events d b first p w)
    (sent : Request events 384 [b, first]) :
    (∀ r : F, r.val < p.recursors.length → Finished events b first p w r) ∧
      w.gtys.length = p.recursors.length ∧ p.recursors.length < 2 ^ 28 := by
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus set.checked (bus := 384) (rows := doneMembers)
      (by simp [buses])) (by decide) sent
  cases List.mem_singleton.mp among
  change [_, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl⟩ := message
  obtain ⟨_, count, types, _⟩ := set.entries.header (live.request (bus := 222)
    (message := [c 27, c 34, c 73, c 70, c 55, c 43, c 40, c 58, c 46, c 64, c 49, c 52, c 61, c 67,
      c 76, c 82, c 37, c 79]) (by decide))
  have loop := npRecsStep_of_request set
    (live.request (bus := 383) (message := [c 27, c 34, c 58, k 0]) (by decide))
  refine ⟨fun r lt => loop.1 r (by rw [count] at lt; exact lt), by rw [types, count], ?_⟩
  rw [count]
  exact live.natBound (col := 58) (by decide)

/-- An index below a bound that fits the field, as a field element. -/
theorem index_cast {i n : Nat} (lt : i < n) (small : n < 2013265921) : ∃ x : F, x.val = i :=
  ⟨⟨i, lt.trans small⟩, rfl⟩

/-- The scope of every generated recursor type, from the closed loop alone. -/
theorem generatedScope (set : Setting key params pvs heights traces events d b first p w)
    (sent : Request events 384 [b, first]) : GeneratedScope p w := by
  obtain ⟨finished, count, small⟩ := npRecsDone_of_request set sent
  intro t mem
  obtain ⟨i, inside, value⟩ := List.getElem_of_mem mem
  rw [count] at inside
  obtain ⟨r, rfl⟩ := index_cast inside (small.trans (by decide))
  obtain ⟨t', atType, defined⟩ := generatedScope_of_request set (finished r inside).1
  cases Option.some.inj ((List.getElem?_eq_some_iff.mpr ⟨_, value⟩).symm.trans atType)
  exact defined

end VLean.K.Nested.Recursor
