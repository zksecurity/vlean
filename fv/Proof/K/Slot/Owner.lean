import Proof.K.Expressions.Arithmetic
import Proof.K.Slot.Closure

/-! A live slot carries the rank that determines where its declaration
comes from. AIR 11 requests one import at rank zero and one local admission
at the recorded rank otherwise. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl Stores Expressions

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def localGate := Swirl.Expr.add (c 0) (.mul (c 72) (k (-1)))

def ownerRequirements : List Requirement :=
  [.split (c 0) (c 7) 30 31,
   .split (c 0) (.add (k 10) (.mul (c 7) (k (-1)))) 32 33,
   .split (c 0) (c 8) 34 35,
   .split (c 0) (c 13) 36 37,
   .zero (.sub (.mul (c 0) (c 70)) (c 72)),
   .request 27 [1] (c 72), .request 26 [1,13] localGate] ++
    zeroTest (c 0) (c 13) 70 71

def checkOwner (key : OracleCircuit) : Bool :=
  (key.circuit.airs[Store.slot.air]?).any fun a =>
    ownerRequirements.all (Requirement.matches a)

structure Owner (events : List Event) (id kind universes rank : F) : Prop where
  kindBound : kind.val ≤ 10
  arityBound : universes.val < 2 ^ 28
  rankBound : rank.val < 2 ^ 28
  origin : (rank = 0 ∧ ((27, [id]), (1 : F)) ∈ events) ∨
    (rank ≠ 0 ∧ ((26, [id,rank]), (1 : F)) ∈ events)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {trace : Trace} {j : Nat} {id kind universes ty value hasValue ax rank : F} {tail : List F}

theorem owner_of_checked {r : Frame} (h : Checked events ownerRequirements r) :
    Owner events (cell r.cur 1) (cell r.cur 7) (cell r.cur 8) (cell r.cur 13) := by
  have rank := h.splitAt (gate := c 0) (value := c 13) (lo := 36) (hi := 37) (by decide) h.live
  have kind := h.splitAt (gate := c 0) (value := c 7) (lo := 30) (hi := 31) (by decide) h.live
  have diff := h.splitAt (gate := c 0) (value := .add (k 10) (.mul (c 7) (k (-1))))
    (lo := 32) (hi := 33) (by decide) h.live
  have slack : ((10 : F) - cell r.cur 7).val < 2 ^ 28 := by
    simp only [total] at diff
    rwa [show (10 : F) - cell r.cur 7 = 10 + cell r.cur 7 * (-1) by grind]
  refine ⟨le_of_slack kind slack, h.splitAt (gate := c 0) (value := c 8)
    (lo := 34) (hi := 35) (by decide) h.live, rank, ?_⟩
  have test := h.zeroTestAt (gate := c 0) (value := c 13) (bit := 70) (inverse := 71)
    (by decide) h.live
  have gate := h.zero (.sub (.mul (c 0) (c 70)) (c 72)) (by decide) #[]
  simp only [total, h.live, Fin.one_mul] at gate test
  by_cases zero : cell r.cur 13 = 0
  · have bit := test.1 zero
    have on : cell r.cur 72 = 1 := by grind
    exact .inl ⟨zero, h.requestAt (bus := 27) (cols := [1]) (gate := c 72) (by decide) on⟩
  · have bit := test.2 zero
    have on : total #[] r localGate = 1 := by simp only [total, localGate, h.live]; grind
    exact .inr ⟨zero, h.requestAt (bus := 26) (cols := [1,13]) (gate := localGate) (by decide) on⟩

theorem owner_of_read (batch : Batch key params pvs heights traces events)
    (inv : checkOwner key = true)
    (row : ReadAt traces .slot trace j id
      (kind :: universes :: ty :: value :: hasValue :: ax :: rank :: tail)) :
    Owner events id kind universes rank := by
  have h := batch.checkedStore (reqs := ownerRequirements) (by decide) inv row
  have fields := row.fieldsEq
  let cur := (frameAt trace #[] j).cur
  change kind :: universes :: ty :: value :: hasValue :: ax :: rank :: tail =
    cell cur 7 :: cell cur 8 :: cell cur 9 :: cell cur 10 :: cell cur 11 :: cell cur 12 ::
    cell cur 13 :: L.cols cur 14 16 at fields
  simp only [List.cons.injEq] at fields
  rw [row.indexEq, fields.1, fields.2.1, fields.2.2.2.2.2.2.1]
  exact owner_of_checked h

theorem owner_of_request (batch : Batch key params pvs heights traces events)
    (inv : checkOwner key = true)
    (sent : ((7, id :: kind :: universes :: ty :: value :: hasValue :: ax :: rank :: tail),
      (1 : F)) ∈ events) : Owner events id kind universes rank := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, t, j, bus, found⟩ := lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Store.bus] at bus ⊢
  subst s
  exact owner_of_read batch inv found

end VLean.K.Slot
