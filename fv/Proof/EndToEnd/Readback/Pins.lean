import Proof.EndToEnd.Readback.Pins.Address
import Spec.TermAdmission.Reserved

/-! The table order here is the order of the reserved pairs in the setup
transcript. Reading an address or reading the corresponding name root
yields the same name. Distinctness follows from those readings. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K J0 Encoder
open K.Slot.Reserved (pinCount addressPin namePin pinDigests_of_replay)
open Core.Admission.Reserved (protectedNames)
abbrev Index := Fin pinCount

def labels : List ConLeche.Name := [
  (.str .anonymous "Nat"),
  (.str (.str .anonymous "Nat") "zero"),
  (.str (.str .anonymous "Nat") "succ"),
  (.str (.str .anonymous "Bool") "true"),
  (.str (.str .anonymous "Bool") "false"),
  (.str .anonymous "String"),
  (.str (.str .anonymous "String") "ofList"),
  (.str .anonymous "Char"),
  (.str (.str .anonymous "Char") "ofNat"),
  (.str (.str .anonymous "List") "nil"),
  (.str (.str .anonymous "List") "cons"),
  (.str .anonymous "Eq"),
  (.str .anonymous "eagerReduce"),
  (.str (.str .anonymous "Nat") "add"),
  (.str (.str .anonymous "Nat") "ble"),
  (.str (.str .anonymous "Nat") "beq"),
  (.str (.str .anonymous "Nat") "sub"),
  (.str (.str .anonymous "Nat") "mul"),
  (.str (.str .anonymous "Nat") "div"),
  (.str (.str .anonymous "Nat") "mod"),
  (.str (.str .anonymous "Nat") "gcd"),
  (.str (.str .anonymous "Nat") "pow"),
  (.str (.str .anonymous "Nat") "land"),
  (.str (.str .anonymous "Nat") "lor"),
  (.str (.str .anonymous "Nat") "xor"),
  (.str (.str .anonymous "Nat") "shiftLeft"),
  (.str (.str .anonymous "Nat") "shiftRight"),
  (.str .anonymous "Quot"),
  (.str (.str .anonymous "Quot") "mk"),
  (.str (.str .anonymous "Quot") "lift"),
  (.str (.str .anonymous "Quot") "ind"),
  (.str (.str .anonymous "Quot") "sound"),
  (.str .anonymous "optParam"),
  (.str .anonymous "autoParam"),
  (.str .anonymous "outParam"),
  (.str .anonymous "semiOutParam")]

def label (i : Index) : ConLeche.Name := labels.getD i.val .anonymous

set_option maxHeartbeats 800000 in
theorem label_injective : Function.Injective label := by
  have checked : ∀ i j : Index, label i = label j → i = j := by decide
  exact fun {i j} => checked i j

set_option maxHeartbeats 800000 in
theorem protected_iff {n : ConLeche.Name} :
    n ∈ protectedNames ↔ ∃ i : Index, n = label i := by
  have cover : protectedNames.all (fun n => (List.finRange pinCount).any (fun i =>
      decide (n = label i))) = true := by decide
  have inside : ∀ i : Index, label i ∈ protectedNames := by decide
  constructor
  · intro h
    obtain ⟨i, _, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ h)
    exact ⟨i, of_decide_eq_true eq⟩
  · rintro ⟨i, rfl⟩
    exact inside i

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem read (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (i : Index) :
    nameAt log (namePin params i) = label i ∧
    addressName log (addressPin params i) = label i := by
  obtain ⟨n, a⟩ := pinDigests_of_replay replay i.isLt
  rw [n, a]
  clear n a
  fin_cases i
  · exact ⟨(name495 replay good).eq, address614 replay good⟩
  · exact ⟨(name503 replay good).eq, address616 replay good⟩
  · exact ⟨(name509 replay good).eq, address618 replay good⟩
  · exact ⟨(name622 replay good).eq, address669 replay good⟩
  · exact ⟨(name626 replay good).eq, address670 replay good⟩
  · exact ⟨(name672 replay good).eq, address7031 replay good⟩
  · exact ⟨(name7033 replay good).eq, address7057 replay good⟩
  · exact ⟨(name2608 replay good).eq, address2997 replay good⟩
  · exact ⟨(name7058 replay good).eq, address7384 replay good⟩
  · exact ⟨(name704 replay good).eq, address3204 replay good⟩
  · exact ⟨(name712 replay good).eq, address3238 replay good⟩
  · exact ⟨(name3003 replay good).eq, address3072 replay good⟩
  · exact ⟨(name7387 replay good).eq, address7394 replay good⟩
  · exact ⟨(name2340 replay good).eq, address2399 replay good⟩
  · exact ⟨(name4786 replay good).eq, address4914 replay good⟩
  · exact ⟨(name5716 replay good).eq, address5832 replay good⟩
  · exact ⟨(name6127 replay good).eq, address6173 replay good⟩
  · exact ⟨(name2251 replay good).eq, address2423 replay good⟩
  · exact ⟨(name5358 replay good).eq, address6798 replay good⟩
  · exact ⟨(name5176 replay good).eq, address6483 replay good⟩
  · exact ⟨(name7396 replay good).eq, address8133 replay good⟩
  · exact ⟨(name1729 replay good).eq, address2446 replay good⟩
  · exact ⟨(name8135 replay good).eq, address8331 replay good⟩
  · exact ⟨(name8333 replay good).eq, address8337 replay good⟩
  · exact ⟨(name8339 replay good).eq, address8477 replay good⟩
  · exact ⟨(name8480 replay good).eq, address8687 replay good⟩
  · exact ⟨(name8690 replay good).eq, address8716 replay good⟩
  · exact ⟨(name8718 replay good).eq, address8722 replay good⟩
  · exact ⟨(name8723 replay good).eq, address8725 replay good⟩
  · exact ⟨(name8727 replay good).eq, address8729 replay good⟩
  · exact ⟨(name8731 replay good).eq, address8733 replay good⟩
  · exact ⟨(name8735 replay good).eq, address8764 replay good⟩
  · exact ⟨(name8767 replay good).eq, address8774 replay good⟩
  · exact ⟨(name8777 replay good).eq, address9650 replay good⟩
  · exact ⟨(name1259 replay good).eq, address1266 replay good⟩
  · exact ⟨(name9653 replay good).eq, address9656 replay good⟩

theorem distinct (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log) :
    Function.Injective (fun i : Index => addressPin params i) := by
  intro i j eq
  apply label_injective
  exact (read replay good i).2.symm.trans
    ((congrArg (addressName log) eq).trans (read replay good j).2)

end VLean.EndToEnd.Pins
