import Proof.EndToEnd.Selection.Pins.Table

/-! Check all 219 addresses in the dependency closure of the six string pins. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def part (i : Nat) := (table.drop (6 * i)).take 6

private theorem checked0 : (part 0).all (checkRow table) = true := by decide +kernel

private theorem checked1 : (part 1).all (checkRow table) = true := by decide +kernel

private theorem checked2 : (part 2).all (checkRow table) = true := by decide +kernel

private theorem checked3 : (part 3).all (checkRow table) = true := by decide +kernel

private theorem checked4 : (part 4).all (checkRow table) = true := by decide +kernel

private theorem checked5 : (part 5).all (checkRow table) = true := by decide +kernel

private theorem checked6 : (part 6).all (checkRow table) = true := by decide +kernel

private theorem checked7 : (part 7).all (checkRow table) = true := by decide +kernel

private theorem checked8 : (part 8).all (checkRow table) = true := by decide +kernel

private theorem checked9 : (part 9).all (checkRow table) = true := by decide +kernel

private theorem checked10 : (part 10).all (checkRow table) = true := by decide +kernel

private theorem checked11 : (part 11).all (checkRow table) = true := by decide +kernel

private theorem checked12 : (part 12).all (checkRow table) = true := by decide +kernel

private theorem checked13 : (part 13).all (checkRow table) = true := by decide +kernel

private theorem checked14 : (part 14).all (checkRow table) = true := by decide +kernel

private theorem checked15 : (part 15).all (checkRow table) = true := by decide +kernel

private theorem checked16 : (part 16).all (checkRow table) = true := by decide +kernel

private theorem checked17 : (part 17).all (checkRow table) = true := by decide +kernel

private theorem checked18 : (part 18).all (checkRow table) = true := by decide +kernel

private theorem checked19 : (part 19).all (checkRow table) = true := by decide +kernel

private theorem checked20 : (part 20).all (checkRow table) = true := by decide +kernel

private theorem checked21 : (part 21).all (checkRow table) = true := by decide +kernel

private theorem checked22 : (part 22).all (checkRow table) = true := by decide +kernel

private theorem checked23 : (part 23).all (checkRow table) = true := by decide +kernel

private theorem checked24 : (part 24).all (checkRow table) = true := by decide +kernel

private theorem checked25 : (part 25).all (checkRow table) = true := by decide +kernel

private theorem checked26 : (part 26).all (checkRow table) = true := by decide +kernel

private theorem checked27 : (part 27).all (checkRow table) = true := by decide +kernel

private theorem checked28 : (part 28).all (checkRow table) = true := by decide +kernel

private theorem checked29 : (part 29).all (checkRow table) = true := by decide +kernel

private theorem checked30 : (part 30).all (checkRow table) = true := by decide +kernel

private theorem checked31 : (part 31).all (checkRow table) = true := by decide +kernel

private theorem checked32 : (part 32).all (checkRow table) = true := by decide +kernel

private theorem checked33 : (part 33).all (checkRow table) = true := by decide +kernel

private theorem checked34 : (part 34).all (checkRow table) = true := by decide +kernel

private theorem checked35 : (part 35).all (checkRow table) = true := by decide +kernel

private theorem checked36 : (part 36).all (checkRow table) = true := by decide +kernel

theorem table_checked : table.all (checkRow table) = true := by
  have chunks : table = [part 0, part 1, part 2, part 3, part 4, part 5, part 6, part 7, part 8, part 9, part 10, part 11, part 12, part 13, part 14, part 15, part 16, part 17, part 18, part 19, part 20, part 21, part 22, part 23, part 24, part 25, part 26, part 27, part 28, part 29, part 30, part 31, part 32, part 33, part 34, part 35, part 36].flatten := by rfl
  conv => lhs; arg 1; rw [chunks]
  simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil,
    checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, Bool.and_true]

end VLean.EndToEnd.Encoder.Pin

#print axioms VLean.EndToEnd.Encoder.Pin.table_checked
