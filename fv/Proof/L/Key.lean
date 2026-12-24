import Proof.L.Boundary
import Proof.L.Signs

set_option autoImplicit false
namespace VLean.L
open Swirl J0

def cols (a : Array F) (start width : Nat) : Digest :=
  (List.range' start width).map (cell a)

@[simp] theorem cols_length (a : Array F) (start width : Nat) :
    (cols a start width).length = width := by simp [cols]

private def consistency : Interaction :=
  ⟨80, [.cur 0, .lit 0, .cur 2], .neg (.cur 1), 0⟩

private def preLimb (j : Nat) : Expr :=
  let half := Expr.lit 1006632961
  let kind := Expr.cur 5
  let profile := Expr.pv 0
  .add (.add (.add
    (.mul (.mul (.mul (.sub profile (.lit 1)) (.sub profile (.lit 2))) half) (.pv (9 + j)))
    (.mul (.mul (.sub (.lit 2) profile) profile) (.pv (25 + j))))
    (.mul (.mul (.sub (.lit 2) kind) kind) (.pv (41 + j))))
    (.mul (.mul (.mul (.sub kind (.lit 1)) kind) half) (.pv (58 + j)))

private def preInteraction : Interaction :=
  ⟨36, .cur 0 :: (List.range 8).map preLimb, .neg (.cur 1), 1⟩

theorem air0_consistency_preHash {params : Array F} {r : Frame} {out : List Event} {p : Pins}
    (h : row Generated.air0 params r = some out) (pv : r.pv = p.profile.toArray)
    (consistent : Received out 80 [0, 0, 0]) :
    Received out 36 (0 :: p.kernelPre.toList) := by
  rw [Received, (row_total h).2] at consistent
  obtain ⟨i, hi, he⟩ := List.mem_map.mp consistent
  have inv : ∀ i ∈ Generated.air0.interactions, i.bus = 80 → i = consistency :=
    by decide +kernel
  have ib : i.bus = 80 := congrArg (fun event : Event => event.1.1) he
  have := inv i hi ib
  subst i
  have msg := congrArg (fun event : Event => event.1.2) he
  have cnt := congrArg Prod.snd he
  simp only [emit, consistency, total, List.map_cons, List.map_nil, List.cons.injEq, true_and]
    at msg cnt
  have live : cell r.cur 1 = 1 := by grind
  have kind := row_zero h (e := .mul (.sub (.lit 1) (.cur 2)) (.cur 5)) (by decide +kernel)
  have kind : cell r.cur 5 = 0 := by
    simpa [total, msg.2] using kind
  have pv0 : cell r.pv 0 = 0 := by simp [cell, pv, Pins.profile]
  have pre := row_emit h (i := preInteraction) (by decide +kernel)
  have limb : ∀ j, total params r (preLimb j) = cell r.pv (9 + j) := by
    intro j
    simp only [preLimb, total, pv0, kind]
    change (1 : F) * cell r.pv (9 + j) + (0 : F) * cell r.pv (25 + j) +
      (0 : F) * cell r.pv (41 + j) + (0 : F) * cell r.pv (58 + j) = _
    simp
  have preEq : ((List.range 8).map fun j => cell r.pv (9 + j)) = p.kernelPre.toList := by
    apply List.ext_getElem (by simp)
    intro j hj hk
    simp only [List.getElem_map, List.getElem_range, cell, pv, Pins.profile,
      List.getElem?_toArray, List.cons_append, List.nil_append, List.append_assoc]
    rw [show 9 + j = (8 + j) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hk)]
    simp [List.getElem?_eq_getElem hk]
  have mapEq : (List.range 8).map (total params r ∘ preLimb) = p.kernelPre.toList := by
    rw [← preEq]
    exact List.map_congr_left (fun j _ => limb j)
  simpa only [Received, emit, preInteraction, List.map_cons, List.map_map,
    total, msg.1, live, mapEq] using pre

#print axioms air0_consistency_preHash

end VLean.L
