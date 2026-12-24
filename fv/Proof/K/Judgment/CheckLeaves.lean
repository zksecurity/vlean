import Proof.K.Point.Term

/-! The Check and Infer rules without judgment premises. Match their expression
and level records against the actual AIRs, then use the existing BaseRow
constructors. No new typing relation is needed. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core Core.Families JudgmentRouting
open Point (Reading guardedZero record)

/-- Store facts are indexed by the requested record, so both a premise
and its conclusion use the same expression at a given index. -/
structure ReadsLeaves (d : Reading) (events : List Event) : Prop where
  lbr : ∀ {i tag x y z l f p a : F},
    ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events → (d.expr i).lbr = l.val
  fvar : ∀ {i x y z l f p a : F},
    ((3, [i, 1, x, y, z, l, f, p, a]), (1 : F)) ∈ events → d.expr i = .fvar x.val (d.expr y)
  sort : ∀ {i x y z l f p a : F},
    ((3, [i, 2, x, y, z, l, f, p, a]), (1 : F)) ∈ events → d.expr i = .sort (d.level x)
  succ : ∀ {i x y p zero pos : F},
    ((4, [i, 2, x, y, p, zero, pos]), (1 : F)) ∈ events → d.level i = .succ (d.level x)

private def eq (i : Nat) (rhs : Swirl.Expr) : Swirl.Expr :=
  guardedZero 0 (.sub (.cur i) rhs)

private def zeros : Nat → List Swirl.Expr
  | 133 => [eq 14 (.lit 1), eq 16 (.cur 1), guardedZero 0 (.cur 6)]
  | 136 => [eq 11 (.lit 2), eq 12 (.cur 19), eq 27 (.lit 2),
      eq 28 (.cur 19), eq 2 (.lit 2), eq 3 (.cur 26)]
  | _ => []

private def reads : Nat → List Interaction
  | 133 => [record 3 1 9, record 3 13 9]
  | 136 => [record 3 1 9, record 3 10 9, record 4 26 7]
  | _ => []

/-- Corresponding Check and Infer leaves use the same local columns. -/
private def checkId : Nat → Nat
  | 143 => 133
  | 146 => 136
  | id => id

def checkLeaves (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    (zeros (checkId a.id)).all a.zeros.contains && (reads (checkId a.id)).all fun it => decide (it ∈ a.interactions)

private structure Active (id : Nat) (params : Array F) (r : Frame) (events : List Event) : Prop where
  live : cell r.cur 0 = 1
  zero : ∀ e ∈ zeros id, total params r e = 0
  send : ∀ it ∈ reads id, emit params r it ∈ events

private theorem Active.column {id : Nat} {params : Array F} {r : Frame} {events : List Event}
    (h : Active id params r events) (i : Nat) (rhs : Swirl.Expr) (mem : eq i rhs ∈ zeros id) :
    cell r.cur i = total params r rhs := by
  have z := h.zero _ mem
  simp only [eq, guardedZero, total, h.live, Fin.one_mul] at z
  grind

private theorem Active.recordAt {id : Nat} {params : Array F} {r : Frame} {events : List Event}
    (h : Active id params r events) (bus start width : Nat)
    (mem : record bus start width ∈ reads id) :
    ((bus, L.cols r.cur start width), (1 : F)) ∈ events := by
  simpa only [emit, record, List.map_map, Function.comp_def, total, h.live, L.cols] using
    h.send _ mem

private theorem active_of_row {key : OracleCircuit} {a : Air} {params : Array F} {r : Frame}
    {out events : List Event} {id : Nat}
    (inventory : checkLeaves key = true) (air : a ∈ key.circuit.airs) (atId : checkId a.id = id)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) : Active id params r events := by
  obtain ⟨zs, regs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inventory a air)
  rw [atId] at zs regs
  exact ⟨live, fun e he => L.row_zero accepted (List.contains_iff_mem.mp
    (List.all_eq_true.mp zs e he)), fun it hi => included _ (L.row_emit accepted
    (of_decide_eq_true (List.all_eq_true.mp regs it hi)))⟩

private theorem fvar {d : Reading} {events : List Event} {params : Array F} {r : Frame}
    (Γ : Context) (store : ReadsLeaves d events) (h : Active 133 params r events) :
    Check Γ.1 Γ.2 (d.expr (cell r.cur 13)) (d.expr (cell r.cur 1)) ∧
    Infer Γ.1 Γ.2 (d.expr (cell r.cur 13)) (d.expr (cell r.cur 1)) := by
  have operand := h.recordAt 3 13 9 (by decide)
  have type := h.recordAt 3 1 9 (by decide)
  have tag : cell r.cur 14 = 1 := h.column 14 (.lit 1) (by decide)
  have ty : cell r.cur 16 = cell r.cur 1 := h.column 16 (.cur 1) (by decide)
  have zero := h.zero (guardedZero 0 (.cur 6)) (by decide)
  simp only [guardedZero, total, h.live, Fin.one_mul] at zero
  change ((3, [cell r.cur 13, cell r.cur 14, cell r.cur 15, cell r.cur 16, cell r.cur 17,
    cell r.cur 18, cell r.cur 19, cell r.cur 20, cell r.cur 21]), (1 : F)) ∈ events at operand
  rw [tag, ty] at operand
  have closed : (d.expr (cell r.cur 1)).lbr = (cell r.cur 6).val :=
    store.lbr (tag := cell r.cur 2) (x := cell r.cur 3) (y := cell r.cur 4) (z := cell r.cur 5)
      (f := cell r.cur 7) (p := cell r.cur 8) (a := cell r.cur 9) type
  rw [zero] at closed
  rw [store.fvar operand]
  exact ⟨.step (fun _ => False) (.core (.base (.check_fvar _ _ ⟨rfl, closed⟩))) (by simp),
    .step (fun _ => False) (.core (.base (.infer_fvar _ _ ⟨rfl, closed⟩))) (by simp)⟩

private theorem sort {d : Reading} {events : List Event} {params : Array F} {r : Frame}
    (Γ : Context) (store : ReadsLeaves d events) (h : Active 136 params r events) :
    Check Γ.1 Γ.2 (d.expr (cell r.cur 10)) (d.expr (cell r.cur 1)) ∧
    Infer Γ.1 Γ.2 (d.expr (cell r.cur 10)) (d.expr (cell r.cur 1)) := by
  have argument := h.recordAt 3 10 9 (by decide)
  have result := h.recordAt 3 1 9 (by decide)
  have level := h.recordAt 4 26 7 (by decide)
  change ((3, [cell r.cur 10, cell r.cur 11, cell r.cur 12, cell r.cur 13, cell r.cur 14,
    cell r.cur 15, cell r.cur 16, cell r.cur 17, cell r.cur 18]), (1 : F)) ∈ events at argument
  change ((3, [cell r.cur 1, cell r.cur 2, cell r.cur 3, cell r.cur 4, cell r.cur 5,
    cell r.cur 6, cell r.cur 7, cell r.cur 8, cell r.cur 9]), (1 : F)) ∈ events at result
  change ((4, [cell r.cur 26, cell r.cur 27, cell r.cur 28, cell r.cur 29, cell r.cur 30,
    cell r.cur 31, cell r.cur 32]), (1 : F)) ∈ events at level
  rw [h.column 11 (.lit 2) (by decide), h.column 12 (.cur 19) (by decide)] at argument
  rw [h.column 2 (.lit 2) (by decide), h.column 3 (.cur 26) (by decide)] at result
  rw [h.column 27 (.lit 2) (by decide), h.column 28 (.cur 19) (by decide)] at level
  simp only [total] at argument result level
  rw [store.sort argument, store.sort result, store.succ level]
  exact ⟨.step (fun _ => False) (.core (.base (.check_sort _ ⟨rfl, rfl⟩))) (by simp),
    .step (fun _ => False) (.core (.base (.infer_sort _ ⟨rfl, rfl⟩))) (by simp)⟩

/-- The nonrecursive Check and Infer rules have identical premises. Each
leaf supplies both judgments, independently of the source bus. -/
theorem typing_of_leaf {bus : Nat} {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {x y k : F} {d : Reading}
    (inventory : checkLeaves key = true) (store : ReadsLeaves d events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus [x, y, k])
    (leaf : route.air ∈ [133,136,143,146]) (Γ : Context) :
    Check Γ.1 Γ.2 (d.expr x) (d.expr y) ∧ Infer Γ.1 Γ.2 (d.expr x) (d.expr y) := by
  have four : route ∈ routes.filter (fun t => decide (t.air ∈ [133,136,143,146])) :=
    List.mem_filter.mpr ⟨provider.listed, by simpa using leaf⟩
  have casesRoute : route =
      ⟨133, 8, 18, [.cur 13, .cur 1, .cur 22], 27, .standalone 0⟩ ∨
      route = ⟨136, 8, 18, [.cur 10, .cur 1, .cur 33], 38, .standalone 0⟩ ∨
      route = ⟨143, 8, 19, [.cur 13, .cur 1, .cur 22], 27, .standalone 0⟩ ∨
      route = ⟨146, 8, 19, [.cur 10, .cur 1, .cur 33], 38, .standalone 0⟩ := by
    change route ∈ [_, _, _, _] at four
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using four
  obtain ⟨m, _, _, msg⟩ := provider.received
  have payload := congrArg (fun e : Event => e.1.2) msg
  rcases casesRoute with rfl | rfl | rfl | rfl
  all_goals first
  | have active := active_of_row inventory (List.mem_of_getElem? provider.airAt)
      (id := 133) (congrArg checkId provider.airId) provider.accepted provider.included provider.live
    change [cell (frameAt trace pv j).cur 13, cell (frameAt trace pv j).cur 1,
      cell (frameAt trace pv j).cur 22] = [x, y, k] at payload
    simp only [List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, _⟩ := payload
    exact fvar Γ store active
  | have active := active_of_row inventory (List.mem_of_getElem? provider.airAt)
      (id := 136) (congrArg checkId provider.airId) provider.accepted provider.included provider.live
    change [cell (frameAt trace pv j).cur 10, cell (frameAt trace pv j).cur 1,
      cell (frameAt trace pv j).cur 33] = [x, y, k] at payload
    simp only [List.cons.injEq, and_true] at payload
    obtain ⟨rfl, rfl, _⟩ := payload
    exact sort Γ store active

theorem check_of_leaf {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {x y k : F} {d : Reading}
    (inventory : checkLeaves key = true) (store : ReadsLeaves d events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x, y, k])
    (leaf : route.air = 133 ∨ route.air = 136) (Γ : Context) :
    Check Γ.1 Γ.2 (d.expr x) (d.expr y) :=
  (typing_of_leaf inventory store provider (by simp; tauto) Γ).1

end VLean.K.Judgment
