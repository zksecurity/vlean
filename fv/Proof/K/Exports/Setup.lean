import Proof.K.CandidateSlots
import Proof.J0.Reference.Join

set_option autoImplicit false
namespace VLean.K.Exports
open Swirl J0

/-- The adapter supplies the logged EXPORT_NODE and EXPORT_EMPTY states,
using the signed slots of the production candidate key. -/
def SetupLogged (params : Array F) (log : Log) : Prop :=
  ∃ node empty : Vector F 8,
    (∀ i : Fin 8, params[400 + 2 * i.val]? = some node[i.val]) ∧
    (∀ i : Fin 8, params[401 + 2 * i.val]? = some (-node[i.val])) ∧
    (∀ i : Fin 8, params[416 + 2 * i.val]? = some empty[i.val]) ∧
    ⟨zero, header 85, node.toList⟩ ∈ log ∧
    ⟨zero, header 86, empty.toList⟩ ∈ log

private theorem getElem?_flatMap_fixed {α β : Type} {width : Nat}
    (f : α → List β) (size : ∀ a, (f a).length = width)
    (xs : List α) (j i : Nat) (hi : i < width) :
    (xs.flatMap f)[width * j + i]? = xs[j]?.bind (fun a => (f a)[i]?) := by
  induction xs generalizing j with
  | nil => simp
  | cons a xs ih =>
    cases j with
    | zero => simp [List.getElem?_append_left (show i < (f a).length by simpa [size])]
    | succ j =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ]
      rw [Nat.mul_succ, List.getElem?_append_right (by rw [size]; omega), size]
      rw [show width * j + width + i - width = width * j + i by omega]
      exact ih j

private def signedLimbs (v : Vector F 8) : List F :=
  v.toList.flatMap fun x => [x, -x]

private theorem signedLimbs_length (v : Vector F 8) : (signedLimbs v).length = 16 := by
  have length (xs : List F) : (xs.flatMap fun x => [x, -x]).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  simp [signedLimbs, length]

private theorem signedParams_at {ds : Array (Vector F 8)} {v : Vector F 8} {j : Nat}
    (hv : ds[j]? = some v) (i : Fin 8) :
    (Generated.signedParams ds)[16 * j + 2 * i.val]? = some v[i.val] ∧
    (Generated.signedParams ds)[16 * j + (2 * i.val + 1)]? = some (-v[i.val]) := by
  have hs : (Generated.signedParams ds).toList = ds.toList.flatMap signedLimbs := by
    simp only [Generated.signedParams, Array.toList_flatMap]
    rfl
  have atSlot (offset : Nat) (h : offset < 16) :
      (Generated.signedParams ds)[16 * j + offset]? = (signedLimbs v)[offset]? := by
    rw [← Array.getElem?_toList, hs, getElem?_flatMap_fixed signedLimbs signedLimbs_length _ _ _ h]
    simp [hv]
  have h0 := atSlot (2 * i.val) (by omega)
  have h1 := atSlot (2 * i.val + 1) (by omega)
  change _ = (v.toList.flatMap fun x => [x, -x])[2 * i.val + 0]? at h0
  rw [getElem?_flatMap_fixed (width := 2) (fun x : F => [x, -x]) (fun _ => rfl)
    _ i.val 0 (by decide)] at h0
  rw [signedLimbs, getElem?_flatMap_fixed (width := 2) (fun x : F => [x, -x]) (fun _ => rfl)
    _ i.val 1 (by decide)] at h1
  have hlimb : v.toList[i.val]? = some v[i.val] := by
    rw [List.getElem?_eq_getElem (by simp), Vector.getElem_toList]
  exact ⟨by simpa [hlimb] using h0, by simpa [hlimb] using h1⟩

/-- K setup roots 25 and 26 are the EXPORT_NODE and EXPORT_EMPTY header
states. Their logged calls suffice for the exact positive and negative AIR
parameters under the production signed slot encoding. -/
theorem SetupLogged.of_signedParams {ds : Array (Vector F 8)} {node empty : Vector F 8}
    {log : Log} (nodeSlot : ds[25]? = some node) (emptySlot : ds[26]? = some empty)
    (nodeLogged : ⟨zero, header 85, node.toList⟩ ∈ log)
    (emptyLogged : ⟨zero, header 86, empty.toList⟩ ∈ log) :
    SetupLogged (Generated.signedParams ds) log := by
  refine ⟨node, empty, fun i => (signedParams_at nodeSlot i).1, ?_,
    fun i => (signedParams_at emptySlot i).1, nodeLogged, emptyLogged⟩
  intro i
  have eq : 401 + 2 * i.val = 16 * 25 + (2 * i.val + 1) := by omega
  rw [eq]
  exact (signedParams_at nodeSlot i).2

end VLean.K.Exports
