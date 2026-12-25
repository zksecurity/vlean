import Proof.EndToEnd.Readback.Recursors.Link

/-! None of the setup addresses is a recursor. Thus reserving their
names and adding the recursor suffixes are compatible. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K J0 Encoder Recursors
open K.Expressions (blocks blocks_of_absorb)
open K.Slot.Reserved (addressPin pinDigests_of_replay)
open private
  path613 path615 path617 path668 path669 path7030 path7056
  path2996 path7383 path3203 path3237 path3071 path7393 path2398
  path4913 path5831 path6172 path2422 path6797 path6482 path8132
  path2445 path8330 path8336 path8476 path8686 path8715 path8721
  path8724 path8728 path8732 path8763 path8773 path9649 path1265
  path9655
  from Proof.EndToEnd.Readback.Pins.Address

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

private theorem first_words {d : J0.Digest} {a b : F} {xs : J0.Digest} {ys : List J0.Digest}
    (path : blocks log d = (a :: b :: xs) :: ys) (ne : [a, b] ≠ [54, 2]) :
    ((blocks log d).headD []).take 2 ≠ [54, 2] := by
  rw [path]
  exact ne

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem address_prefix (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (i : Index) : ((blocks log (addressPin params i)).headD []).take 2 ≠ [54, 2] := by
  obtain ⟨_, a⟩ := pinDigests_of_replay replay i.isLt
  rw [a]
  clear a
  fin_cases i
  · exact first_words (path613 replay good) (by decide)
  · exact first_words (path615 replay good) (by decide)
  · exact first_words (path617 replay good) (by decide)
  · exact first_words (path668 replay good) (by decide)
  · exact first_words (path669 replay good) (by decide)
  · exact first_words (path7030 replay good) (by decide)
  · exact first_words (path7056 replay good) (by decide)
  · exact first_words (path2996 replay good) (by decide)
  · exact first_words (path7383 replay good) (by decide)
  · exact first_words (path3203 replay good) (by decide)
  · exact first_words (path3237 replay good) (by decide)
  · exact first_words (path3071 replay good) (by decide)
  · exact first_words (path7393 replay good) (by decide)
  · exact first_words (path2398 replay good) (by decide)
  · exact first_words (path4913 replay good) (by decide)
  · exact first_words (path5831 replay good) (by decide)
  · exact first_words (path6172 replay good) (by decide)
  · exact first_words (path2422 replay good) (by decide)
  · exact first_words (path6797 replay good) (by decide)
  · exact first_words (path6482 replay good) (by decide)
  · exact first_words (path8132 replay good) (by decide)
  · exact first_words (path2445 replay good) (by decide)
  · exact first_words (path8330 replay good) (by decide)
  · exact first_words (path8336 replay good) (by decide)
  · exact first_words (path8476 replay good) (by decide)
  · exact first_words (path8686 replay good) (by decide)
  · exact first_words (path8715 replay good) (by decide)
  · exact first_words (path8721 replay good) (by decide)
  · exact first_words (path8724 replay good) (by decide)
  · exact first_words (path8728 replay good) (by decide)
  · exact first_words (path8732 replay good) (by decide)
  · exact first_words (path8763 replay good) (by decide)
  · exact first_words (path8773 replay good) (by decide)
  · exact first_words (path9649 replay good) (by decide)
  · exact first_words (path1265 replay good) (by decide)
  · exact first_words (path9655 replay good) (by decide)

theorem not_child (setup : K.History.Setup params log) (i : Index)
    {p : J0.Digest} {n : Number} (h : Link log p (addressPin params i) n) : False := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨_, _, _, _, _, _, _, child⟩ := h
  apply address_prefix replay setup.good i
  rw [blocks_of_absorb setup.good child]
  rfl

end VLean.EndToEnd.Pins
