import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Recursors.Link

/-! None of the setup addresses is a recursor. Thus reserving their
names and adding the recursor suffixes are compatible. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K J0 Encoder Recursors
open K.Expressions (blocks blocks_of_absorb)
open K.Slot.Reserved (addressPin pinDigests_of_replay)
open private
  path614 path616 path618 path669 path670 path7031 path7057
  path2997 path7384 path3204 path3238 path3072 path7394 path2399
  path4914 path5832 path6173 path2423 path6798 path6483 path8133
  path2446 path8331 path8337 path8477 path8687 path8716 path8722
  path8725 path8729 path8733 path8764 path8774 path9650 path1266
  path9656
  from Proof.EndToEnd.Readback.Pins.Address

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}

private theorem first_words {x : J0.Digest} {a b c d e g : F} {xs : J0.Digest} {ys : List J0.Digest}
    (path : blocks log x = (a :: b :: c :: d :: e :: g :: xs) :: ys)
    (ne : [a, b, c, d, e, g] ≠ address![54, 2]) :
    ((blocks log x).headD []).take 6 ≠ address![54, 2] := by
  rw [path]
  exact ne

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem address_prefix (replay : ExportCore.SetupReplay arena params log) (good : ¬Bad log)
    (i : Index) : ((blocks log (addressPin params i)).headD []).take 6 ≠ address![54, 2] := by
  obtain ⟨_, a⟩ := pinDigests_of_replay replay i.isLt
  rw [a]
  clear a
  fin_cases i
  · exact first_words (path614 replay good) (by decide)
  · exact first_words (path616 replay good) (by decide)
  · exact first_words (path618 replay good) (by decide)
  · exact first_words (path669 replay good) (by decide)
  · exact first_words (path670 replay good) (by decide)
  · exact first_words (path7031 replay good) (by decide)
  · exact first_words (path7057 replay good) (by decide)
  · exact first_words (path2997 replay good) (by decide)
  · exact first_words (path7384 replay good) (by decide)
  · exact first_words (path3204 replay good) (by decide)
  · exact first_words (path3238 replay good) (by decide)
  · exact first_words (path3072 replay good) (by decide)
  · exact first_words (path7394 replay good) (by decide)
  · exact first_words (path2399 replay good) (by decide)
  · exact first_words (path4914 replay good) (by decide)
  · exact first_words (path5832 replay good) (by decide)
  · exact first_words (path6173 replay good) (by decide)
  · exact first_words (path2423 replay good) (by decide)
  · exact first_words (path6798 replay good) (by decide)
  · exact first_words (path6483 replay good) (by decide)
  · exact first_words (path8133 replay good) (by decide)
  · exact first_words (path2446 replay good) (by decide)
  · exact first_words (path8331 replay good) (by decide)
  · exact first_words (path8337 replay good) (by decide)
  · exact first_words (path8477 replay good) (by decide)
  · exact first_words (path8687 replay good) (by decide)
  · exact first_words (path8716 replay good) (by decide)
  · exact first_words (path8722 replay good) (by decide)
  · exact first_words (path8725 replay good) (by decide)
  · exact first_words (path8729 replay good) (by decide)
  · exact first_words (path8733 replay good) (by decide)
  · exact first_words (path8764 replay good) (by decide)
  · exact first_words (path8774 replay good) (by decide)
  · exact first_words (path9650 replay good) (by decide)
  · exact first_words (path1266 replay good) (by decide)
  · exact first_words (path9656 replay good) (by decide)

theorem not_child (setup : K.History.Setup params log) (i : Index)
    {p : J0.Digest} {n : Number} (h : Link log p (addressPin params i) n) : False := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨_, _, _, _, _, _, _, child⟩ := h
  apply address_prefix replay setup.good i
  rw [blocks_of_absorb setup.good child]
  rfl

end VLean.EndToEnd.Pins
