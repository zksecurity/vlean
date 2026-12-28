import Proof.K.Judgment.Grouped.Premises

/-! The two NatSafe providers of AIR 235, `Rule::nat_safe` in
`crates/vlean-circuit/src/rule/guard.rs`. A unit request on bus 149 is
interpreted with the Red premise or the Stuck premise of its provider row,
both at strictly smaller ranks. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Grouped
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on need natural)
open Normal (Active record)
open Stuck (child)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- `nat-safe-red`. Fields e 2, w 11, rank 20. -/
def safeRed : LevelNorm.Member where
  air := 235
  selector := 0
  mult := 37
  bus := 149
  message := [c 2, c 11, c 20]
  zeros := [on 0 (c 7), on 0 (c 16)]
  reads := [record 0 3 2 9, record 0 3 11 9, need 0 20 [c 2, c 11, c 25]]
  splits := [natural 0 20, child (c 0) 20 25]

/-- `nat-safe-stuck`. Fields e 2, head 11, w 20, rank 29. -/
def safeStuck : LevelNorm.Member where
  air := 235
  selector := 1
  mult := 38
  bus := 149
  message := [c 2, c 20, c 29]
  zeros := app 1 2 11 20 ++ [on 1 (c 7), on 1 (c 25)]
  reads := [record 1 3 2 9, record 1 3 20 9, need 1 148 [c 2, k 0, c 34]]
  splits := [natural 1 29, child (c 1) 29 34]

def safeMembers : List LevelNorm.Member := [safeRed, safeStuck]

/-- Every interaction on bus 149 is a request with a bit count or one of
the two providers of AIR 235. -/
def checkNatSafe (key : OracleCircuit) : Bool := Normal.checkBus key 149 safeMembers

/-- Ranked NatSafe requests below a rank. -/
def SafeBelow (d : Point.Reading) (Γ : Context) (events : List Event) (limit : Nat) : Prop :=
  ∀ {e w rank : F}, rank.val < limit → ((149, [e, w, rank]), (1 : F)) ∈ events →
    Recursive.NatSafe (Recursive.Full Γ.1 Γ.2) (d.expr e) (d.expr w)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- Both bus 149 providers are interpreted with the Core constructors. The
rank of the request is a 28-bit natural. -/
theorem safe_step (store : Store key params pvs heights traces events d)
    (inventory : checkNatSafe key = true) (routing : Routing key params pvs traces events)
    (ranges : Normal.checkStuckRanks key = true) {e w rank : F}
    (sent : ((149, [e, w, rank]), (1 : F)) ∈ events)
    (earlier : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (stuckEarlier : Normal.StuckBelow (d.reading traces) Γ events rank.val) :
    Recursive.NatSafe (Recursive.Full Γ.1 Γ.2) (readExpr d traces e) (readExpr d traces w) := by
  obtain ⟨m, hm, r, h, payload⟩ :=
    Normal.provider_of_request store.batch inventory (by decide) sent
  simp only [safeMembers, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [safeRed, safeStuck, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at payload <;>
    obtain ⟨rfl, rfl, rfl⟩ := payload
  · have premise : ((20, [cell r.cur 2, cell r.cur 11, cell r.cur 25]), (1 : F)) ∈ events :=
      h.request (message := [c 2, c 11, c 25]) (by decide)
    obtain ⟨bound, supplies⟩ := routing.ranked (bus := 20)
      (pre := [cell r.cur 2, cell r.cur 11]) (by decide) premise
    have lt := Stuck.smaller h (gate := c 0) (parent := 20) (rank := 25) (by decide)
      (by decide) h.live bound
    exact Recursive.baseFull (.nat_safe_red _ _ (earlier.red lt supplies)
      ⟨Stuck.closed h store (subject := 2) (by decide) (by decide),
        Stuck.closed h store (subject := 11) (by decide) (by decide)⟩)
  · have shape := app_read h store (node := 2) (fn := 11) (arg := 20) (by decide) (by decide)
    have premise : ((148, [cell r.cur 2, if false then 1 else 0, cell r.cur 34]), (1 : F)) ∈
        events := h.request (message := [c 2, k 0, c 34]) (by decide)
    have halt := Stuck.stuckBelow h store.batch ranges (id := 2) (rank := 34) (gate := c 1)
      (by decide) (by decide) h.live premise stuckEarlier
    have closed := Stuck.closed h store (subject := 2) (by decide) (by decide)
    have closed' := Stuck.closed h store (subject := 20) (by decide) (by decide)
    rw [shape] at halt closed ⊢
    exact Recursive.baseFull (.nat_safe_stuck _ _ halt ⟨closed, closed'⟩)

theorem safe_rank (store : Store key params pvs heights traces events d)
    (inventory : checkNatSafe key = true) {e w rank : F}
    (sent : ((149, [e, w, rank]), (1 : F)) ∈ events) : rank.val < 2 ^ 28 := by
  obtain ⟨m, hm, r, h, payload⟩ :=
    Normal.provider_of_request store.batch inventory (by decide) sent
  simp only [safeMembers, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [safeRed, safeStuck, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at payload <;>
    obtain ⟨_, _, rfl⟩ := payload <;> exact h.natBound (by decide)

end VLean.K.Judgment.Grouped
