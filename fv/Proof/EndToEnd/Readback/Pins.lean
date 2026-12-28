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
  · exact ⟨(name494 replay good).eq, address613 replay good⟩
  · exact ⟨(name502 replay good).eq, address615 replay good⟩
  · exact ⟨(name508 replay good).eq, address617 replay good⟩
  · exact ⟨(name621 replay good).eq, address668 replay good⟩
  · exact ⟨(name625 replay good).eq, address669 replay good⟩
  · exact ⟨(name671 replay good).eq, address7030 replay good⟩
  · exact ⟨(name7032 replay good).eq, address7056 replay good⟩
  · exact ⟨(name2607 replay good).eq, address2996 replay good⟩
  · exact ⟨(name7057 replay good).eq, address7383 replay good⟩
  · exact ⟨(name703 replay good).eq, address3203 replay good⟩
  · exact ⟨(name711 replay good).eq, address3237 replay good⟩
  · exact ⟨(name3002 replay good).eq, address3071 replay good⟩
  · exact ⟨(name7386 replay good).eq, address7393 replay good⟩
  · exact ⟨(name2339 replay good).eq, address2398 replay good⟩
  · exact ⟨(name4785 replay good).eq, address4913 replay good⟩
  · exact ⟨(name5715 replay good).eq, address5831 replay good⟩
  · exact ⟨(name6126 replay good).eq, address6172 replay good⟩
  · exact ⟨(name2250 replay good).eq, address2422 replay good⟩
  · exact ⟨(name5357 replay good).eq, address6797 replay good⟩
  · exact ⟨(name5175 replay good).eq, address6482 replay good⟩
  · exact ⟨(name7395 replay good).eq, address8132 replay good⟩
  · exact ⟨(name1728 replay good).eq, address2445 replay good⟩
  · exact ⟨(name8134 replay good).eq, address8330 replay good⟩
  · exact ⟨(name8332 replay good).eq, address8336 replay good⟩
  · exact ⟨(name8338 replay good).eq, address8476 replay good⟩
  · exact ⟨(name8479 replay good).eq, address8686 replay good⟩
  · exact ⟨(name8689 replay good).eq, address8715 replay good⟩
  · exact ⟨(name8717 replay good).eq, address8721 replay good⟩
  · exact ⟨(name8722 replay good).eq, address8724 replay good⟩
  · exact ⟨(name8726 replay good).eq, address8728 replay good⟩
  · exact ⟨(name8730 replay good).eq, address8732 replay good⟩
  · exact ⟨(name8734 replay good).eq, address8763 replay good⟩
  · exact ⟨(name8766 replay good).eq, address8773 replay good⟩
  · exact ⟨(name8776 replay good).eq, address9649 replay good⟩
  · exact ⟨(name1258 replay good).eq, address1265 replay good⟩
  · exact ⟨(name9652 replay good).eq, address9655 replay good⟩

theorem distinct (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log) :
    Function.Injective (fun i : Index => addressPin params i) := by
  intro i j eq
  apply label_injective
  exact (read replay good i).2.symm.trans
    ((congrArg (addressName log) eq).trans (read replay good j).2)

end VLean.EndToEnd.Pins
