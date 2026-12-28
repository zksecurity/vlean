import Proof.K.Judgment.Application.Stores
import Proof.K.Judgment.Requests

/-! Reading a standalone Check, Infer or Red rule. The same row that
supplies the requested triple must supply the conclusion's two closed
expression records. A rule can request other judgments only at smaller
ranks when using the descent lemma below. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Rule
open Swirl Core Core.Families Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

def record (start : Nat) : Requirement := .request 3 (List.range' start 9) (c 0)

def gap (parent child : Nat) := k (-1) +ₑ c parent +ₑ c child *ₑ k (-1)

def smaller (parent child : Nat) : Requirement :=
  .split (c 0) (gap parent child) (child+1) (child+2)

structure Layout where
  air : Nat
  left : Nat
  right : Nat
  rank : Nat
  reads : List Requirement
  inst : List Interaction := []

def Layout.reqs (l : Layout) : List Requirement :=
  [record l.left, record l.right, equalWhen 0 (l.left + 5) (k 0),
    equalWhen 0 (l.right + 5) (k 0)] ++ l.reads

def Layout.matches (l : Layout) (key : OracleCircuit) : Bool :=
  (key.circuit.airs[l.air]?).any fun a =>
    l.reqs.all Requirement.current && l.reqs.all (Requirement.matches a) &&
      l.inst.all a.interactions.contains

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {l : Layout} {r : Frame} {d : Decoders}

structure Active (l : Layout) (params : Array F) (events : List Event) (r : Frame) : Prop where
  checked : Checked events l.reqs r
  extra : ∀ it ∈ l.inst, emit params r it ∈ events
  rank : (cell r.cur l.rank).val < 2 ^ 28

theorem of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {bus : Nat} {x y rank : F}
    (inventory : l.matches key = true)
    (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events bus [x,y,rank])
    (selected : route.air = l.air) (onBus : IsJudgmentBus bus)
    (layout : ∀ t ∈ routes, t.air = l.air →
      t.gate = .standalone 0 ∧ t.message = [c l.left, c l.right, c l.rank]) :
    let r := frameAt trace pv j
    Active l params events r ∧ cell r.cur l.left = x ∧ cell r.cur l.right = y ∧
      cell r.cur l.rank = rank := by
  obtain ⟨gate, msg⟩ := layout route provider.listed selected
  have live := provider.live
  rw [gate] at live
  have airAt := provider.airAt
  rw [selected] at airAt
  simp only [Layout.matches, airAt, Option.any_some, Bool.and_eq_true] at inventory
  obtain ⟨_, _, _, eq⟩ := provider.received
  have values := congrArg (fun e : Event => e.1.2) eq
  simp only [emit, Route.provider, msg, List.map_cons, List.map_nil, total, List.cons.injEq,
    and_true] at values
  have self : HasProvider key params pvs traces events bus [x,y,rank] :=
    ⟨_, _, _, _, _, _, provider⟩
  have bound := Ranks.MatchedProvider.rank_lt (bus := bus) (pre := [x,y]) (rank := rank)
    routing.ranks (by rcases onBus with h | h | h | h <;> rw [h] <;> decide) routing.range self.matched
  refine ⟨⟨.of_row routing.range provider.accepted provider.included live inventory.1.1
    inventory.1.2 rfl, ?_, by rw [values.2.2]; exact bound⟩, values⟩
  intro it mem
  exact provider.included _ (L.row_emit provider.accepted
    (List.contains_iff_mem.mp (List.all_eq_true.mp inventory.2 it mem)))

theorem Active.expr (h : Active l params events r) {i : Nat} (mem : record i ∈ l.reqs) :
    Application.ExprRequest events r i :=
  h.checked.requestAt (gate := c 0) (bus := 3) (cols := List.range' i 9) mem h.checked.live

theorem Active.col (h : Active l params events r) {i : Nat} {v : Swirl.Expr}
    (mem : equalWhen 0 i v ∈ l.reqs) : cell r.cur i = total #[] r v :=
  h.checked.equalAt mem h.checked.live

theorem Active.closed (h : Active l params events r)
    (store : Application.Store key params pvs heights traces events d) :
    closedPair (readExpr d traces (cell r.cur l.left)) (readExpr d traces (cell r.cur l.right)) := by
  have left := store.lbr (h.expr (i := l.left) (by simp [Layout.reqs]))
  have right := store.lbr (h.expr (i := l.right) (by simp [Layout.reqs]))
  have lzero : cell r.cur (l.left + 5) = 0 := h.col (v := k 0) (by simp [Layout.reqs])
  have rzero : cell r.cur (l.right + 5) = 0 := h.col (v := k 0) (by simp [Layout.reqs])
  rw [lzero] at left
  rw [rzero] at right
  exact ⟨left, right⟩

theorem Active.descent (h : Active l params events r)
    (routing : Routing key params pvs traces events) {bus child : Nat} {pre : List F}
    (kind : IsJudgmentBus bus)
    (req : ((bus, pre ++ [cell r.cur child]), (1 : F)) ∈ events)
    (mem : smaller l.rank child ∈ l.reqs) :
    (cell r.cur child).val < (cell r.cur l.rank).val ∧
    HasProvider key params pvs traces events bus (pre ++ [cell r.cur child]) := by
  obtain ⟨bound, provider⟩ := routing.ranked kind req
  have diff := h.checked.splitAt (gate := c 0) (value := gap l.rank child)
    (lo := child+1) (hi := child+2) mem h.checked.live
  exact ⟨(Range.lt28 bound h.rank diff (by simp only [gap, total]; grind)).1, provider⟩

end VLean.K.Judgment.Rule
