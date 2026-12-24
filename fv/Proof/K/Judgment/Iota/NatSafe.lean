import Proof.K.Judgment.Iota.Premises

/-! The two NatSafe providers of AIR 235, from `Rule::nat_safe` in
`crates/vlean-circuit/src/rule/guard.rs`. The first concludes from a
reduction, the second from a stuck application whose argument is the
safe term. Either premise has a checked rank below the provider's. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions
open Application (Store)
open LevelNorm (on eq need natural)
open Normal (Active record)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- `nat-safe-red`. Fields e 2, safe 11, rank 20, premise rank 25. -/
private def natSafeRed : LevelNorm.Member where
  air := 235
  selector := 0
  mult := 37
  bus := 149
  message := [c 2, c 11, c 20]
  zeros := [on 0 (c 7), on 0 (c 16)]
  reads := [record 0 3 2 9, record 0 3 11 9, need 0 20 [c 2, c 11, c 25]]
  splits := [natural 0 20, Stuck.child (c 0) 20 25]

/-- `nat-safe-stuck`. Fields e 2, head 11, safe 20, rank 29, premise
rank 34. `e` is the application of the head to the safe term. -/
private def natSafeStuck : LevelNorm.Member where
  air := 235
  selector := 1
  mult := 38
  bus := 149
  message := [c 2, c 20, c 29]
  zeros := [on 1 (c 7), on 1 (c 25), eq 1 3 (k 4), eq 1 4 (c 11), eq 1 5 (c 20)]
  reads := [record 1 3 2 9, record 1 3 20 9, need 1 148 [c 2, k 0, c 34]]
  splits := [natural 1 29, Stuck.child (c 1) 29 34]

def checkNatSafe (key : OracleCircuit) : Bool :=
  Normal.checkBus key 149 [natSafeRed, natSafeStuck]

#guard Generated.candidateCircuit.any checkNatSafe

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

theorem readsNatSafe (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (checked : checkNatSafe key = true) (ranges : Normal.checkStuckRanks key = true) :
    ReadsNatSafe key params pvs traces events d Γ := by
  intro e safe rank sent
  obtain ⟨m, hm, r, h, payload⟩ := Normal.provider_of_request store.batch checked (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;>
    simp only [natSafeRed, natSafeStuck, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at payload <;>
    obtain ⟨rfl, rfl, rfl⟩ := payload
  · refine ⟨h.natBound (by decide), fun ih _ => ?_⟩
    have req : ((20, [cell r.cur 2, cell r.cur 11, cell r.cur 25]), (1 : F)) ∈ events :=
      h.request (message := [c 2, c 11, c 25]) (by decide)
    obtain ⟨bound, supplies⟩ := routing.ranked (bus := 20)
      (pre := [cell r.cur 2, cell r.cur 11]) (by decide) req
    have lt := Stuck.smaller h (gate := c 0) (parent := 20) (rank := 25) (by decide) (by decide)
      h.live bound
    exact .step _ (.core (.base (.nat_safe_red _ _ (ih.red lt supplies)
      ⟨Stuck.closed h store (subject := 2) (by decide) (by decide),
        Stuck.closed h store (subject := 11) (by decide) (by decide)⟩)))
      (fun _ premise => premise)
  · refine ⟨h.natBound (by decide), fun _ stuck => ?_⟩
    have req : ((148, [cell r.cur 2, if false then 1 else 0, cell r.cur 34]), (1 : F)) ∈ events :=
      h.request (message := [c 2, k 0, c 34]) (by decide)
    have neutral := Stuck.stuckBelow h store.batch ranges (gate := c 1) (parent := 29) (id := 2)
      (rank := 34) (neutral := false) (by decide) (by decide) h.live req stuck
    have app : readExpr d traces (cell r.cur 2) =
        .app (readExpr d traces (cell r.cur 4)) (readExpr d traces (cell r.cur 5)) :=
      store.app (h.expr (start := 2) (by decide)).fields (h.column (rhs := k 4) (by decide))
    have arg : cell r.cur 5 = cell r.cur 20 := h.column (rhs := c 20) (by decide)
    have closedE := Stuck.closed h store (subject := 2) (by decide) (by decide)
    have closedW := Stuck.closed h store (subject := 20) (by decide) (by decide)
    rw [app, arg] at neutral closedE
    rw [app, arg]
    exact .step _ (.core (.base (.nat_safe_stuck _ _ neutral ⟨closedE, closedW⟩)))
      (fun _ premise => premise)

end VLean.K.Judgment.Iota
