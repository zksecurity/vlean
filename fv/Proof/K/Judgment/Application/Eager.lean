import Proof.K.Judgment.Application.Rows
import Proof.K.Judgment.Application.Stores
import Proof.K.ExportCore.SetupReplay

/-! The open Check application uses the actual expression and Address
requests guarded by the three shape tests. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Application
open Swirl Core Expressions ExportCore
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

set_option maxRecDepth 20000 in
private theorem eagerRoot : SetupData.roots[57]? = some 7393 := rfl

theorem eagerPin_negative {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
    (replay : SetupReplay arena params log) (i : Nat) (lt : i < 8) :
    cell params (913 + 2*i) = -cell params (912 + 2*i) := by
  obtain ⟨pos, neg⟩ := replay.root 57 7393 eagerRoot ⟨i, lt⟩
  change params[912 + 2*i]? = _ at pos
  change params[912 + (2*i+1)]? = _ at neg
  rw [show 913 + 2*i = 912 + (2*i+1) by omega]
  simp [cell, pos, neg]

private theorem notEager_of_shape {env : Environment} (e : VLean.Expr)
    (h : ∀ {s us x y}, e = .app (.app (.const s us) x) y → env.eagerReduce s = false) :
    notEager env e := by
  cases e <;> try trivial
  rename_i fn arg
  cases fn <;> try trivial
  rename_i hd x
  cases hd <;> try trivial
  exact h rfl

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {env : Environment} {refs : References}

theorem Active.notEager (h : Active .checkOpen params r events)
    (store : Store key params pvs heights traces events d)
    (address : ReadsEagerAddress params d refs env events)
    (negative : ∀ i < 8, cell params (913 + 2*i) = -cell params (912 + 2*i)) :
    Core.notEager env (readExpr d traces (cell r.cur 55)) := by
  apply notEager_of_shape
  intro slot us x y shape
  have outer : ExprRequest events r 55 := h.recordAt (by decide)
  obtain ⟨tag, fn⟩ := store.app_fields outer.fields shape
  have eagerMem (e : Swirl.Expr) (mem : e ∈ eagerZeros) : e ∈ zeros .checkOpen := by
    exact List.mem_append_right _ mem
  have outerOn : cell r.cur 121 = 1 :=
    h.select_one (gate := 0) (value := .add (k (-4)) (c 56)) (bit := 119) (inverse := 120)
      (fun e mem => eagerMem e (by simp only [eagerZeros, List.mem_append]; tauto)) h.live (by
        change (-4 : F) + cell r.cur 56 = 0
        rw [show cell r.cur 56 = 4 from tag]
        decide)
  have inner : ((3, [cell r.cur 57, cell r.cur 122, cell r.cur 123, cell r.cur 124, cell r.cur 125,
    cell r.cur 126, cell r.cur 127, cell r.cur 128, cell r.cur 129]), (1 : F)) ∈ events :=
    h.requestAt (gate := 121) (msg := c 57 :: (List.range' 122 8).map c) (by decide) outerOn
  obtain ⟨tag, hd⟩ := store.app_fields inner fn
  have innerOn : cell r.cur 132 = 1 :=
    h.select_one (gate := 121) (value := .add (k (-4)) (c 122)) (bit := 130) (inverse := 131)
      (fun e mem => eagerMem e (by simp only [eagerZeros, List.mem_append]; tauto)) outerOn (by
        change (-4 : F) + cell r.cur 122 = 0
        rw [tag]
        decide)
  have head : ((3, [cell r.cur 123, cell r.cur 133, cell r.cur 134, cell r.cur 135, cell r.cur 136,
    cell r.cur 137, cell r.cur 138, cell r.cur 139, cell r.cur 140]), (1 : F)) ∈ events :=
    h.requestAt (gate := 132) (msg := c 123 :: (List.range' 133 8).map c) (by decide) innerOn
  obtain ⟨tag, slotEq⟩ := store.const_fields head hd
  have headOn : cell r.cur 143 = 1 :=
    h.select_one (gate := 132) (value := .add (k (-3)) (c 133)) (bit := 141) (inverse := 142)
      (fun e mem => eagerMem e (by simp only [eagerZeros, List.mem_append]; tauto)) innerOn (by
        change (-3 : F) + cell r.cur 133 = 0
        rw [tag]
        decide)
  cases eager : env.eagerReduce slot with
  | false => rfl
  | true =>
    exfalso
    let digest : J0.Digest := (List.range 8).map (fun i => cell r.cur (144+i))
    have unit : ((28, cell r.cur 134 :: digest), (1 : F)) ∈ events :=
      h.requestAt (gate := 143) (msg := c 134 :: (List.range' 144 8).map c) (by decide) headOn
    have pin := address.pin unit (by rw [address.slot unit, slotEq, eager])
    have limb (i : Nat) (lt : i < 8) : cell r.cur (144+i) = cell params (912+2*i) := by
      have eq := congrArg (fun xs : J0.Digest => xs[i]?) pin
      simpa [digest, paramDigest, List.getElem?_map, List.getElem?_range lt] using eq
    have matchPrefix (n : Nat) (le : n ≤ 8) : cell r.cur (eagerGate n) = 1 := by
      induction n with
      | zero => exact headOn
      | succ i ih =>
        have lt : i < 8 := by omega
        rw [show eagerGate (i+1) = 154 + 3*i by simp [eagerGate]; omega]
        refine h.select_one (gate := eagerGate i) (bit := 152+3*i) (inverse := 153+3*i)
          (value := .add (.param (913+2*i)) (c (144+i))) ?_ (ih (by omega)) ?_
        · intro e mem
          apply eagerMem
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr lt, mem⟩))
        · change cell params (913+2*i) + cell r.cur (144+i) = 0
          rw [negative i lt, limb i lt]
          grind
    have forbidden : cell r.cur 175 = 0 := h.column (rhs := k 0) (by decide) h.live
    exact (by decide : (1 : F) ≠ 0) ((matchPrefix 8 (by decide)).symm.trans forbidden)

end VLean.K.Judgment.Application
