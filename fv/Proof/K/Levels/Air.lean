import Proof.K.Stores.Order

/-! The exact constraints and interactions of K's level store, AIR 8, in VK order.
Rust: `crates/vlean-circuit/src/store.rs`, `level_air`.

Columns of the common trace:

* 0 live, 1 seq, 2 next row live, 3–4 limbs of seq, 5–6 limbs of `next seq - seq - 1`
* 7 kind, 8 x, 9 y, 10 lpb, 11 zero, 12 positive (the six stored fields), 13–14 limbs of lpb
* 15–17 ZERO: indicator of `kind = 0`, its inverse witness, gate
* 18–20 PARAM: indicator, inverse witness, gate. 21–22 limbs of x
* 23–25 SUCC: indicator, inverse witness, gate. 26–27 limbs of `seq - x - 1`,
  28–33 the six fields read at x
* 34–36 MAX: indicator, inverse witness, gate. 37–38 limbs of `seq - x - 1`,
  39–40 limbs of `seq - y - 1`, 41–46 the fields read at x, 47–52 the fields read at y,
  53 left operand selected, 54 selected difference, 55–56 limbs of the absolute
  difference, 57 product of the zero flags, 58 product of the positive flags
* 59–61 IMAX: indicator, inverse witness, gate. 62–65, 66–71, 72–77, 78, 79, 80–81
  as for MAX
* 82 provider multiplicity -/

set_option autoImplicit false
namespace VLean.K.Levels
open Swirl

def zeros : List Swirl.Expr := [
  -- live prefix, strictly increasing seq
  .mul (.cur 0) (.add (.lit (-1)) (.cur 0)),
  .mul .transition (.sub (.cur 2) (.next 0)),
  .mul .last (.cur 2),
  .mul (.add (.lit 1) (.mul (.cur 0) (.lit (-1)))) (.cur 2),
  .mul (.cur 0) (.sub (.cur 1) (.add (.cur 3) (.mul (.cur 4) (.lit 65536)))),
  .mul (.cur 2) (.sub (.add (.add (.lit (-1)) (.next 1)) (.mul (.cur 1) (.lit (-1))))
    (.add (.cur 5) (.mul (.cur 6) (.lit 65536)))),
  .mul (.cur 2) (.add (.lit (-1)) (.cur 2)),
  -- lpb is in range
  .mul (.cur 0) (.sub (.cur 10) (.add (.cur 13) (.mul (.cur 14) (.lit 65536)))),
  -- ZERO
  .mul (.cur 0) (.mul (.cur 7) (.cur 15)),
  .mul (.cur 0) (.sub (.mul (.cur 7) (.cur 16)) (.add (.lit 1) (.mul (.cur 15) (.lit (-1))))),
  .sub (.mul (.cur 0) (.cur 15)) (.cur 17),
  .mul (.cur 17) (.cur 9),
  .mul (.cur 17) (.cur 8),
  .mul (.cur 17) (.cur 10),
  .mul (.cur 17) (.sub (.cur 11) (.lit 1)),
  .mul (.cur 17) (.cur 12),
  -- PARAM
  .mul (.cur 0) (.mul (.add (.lit (-1)) (.cur 7)) (.cur 18)),
  .mul (.cur 0) (.sub (.mul (.add (.lit (-1)) (.cur 7)) (.cur 19))
    (.add (.lit 1) (.mul (.cur 18) (.lit (-1))))),
  .sub (.mul (.cur 0) (.cur 18)) (.cur 20),
  .mul (.cur 20) (.cur 9),
  .mul (.cur 20) (.sub (.cur 8) (.add (.cur 21) (.mul (.cur 22) (.lit 65536)))),
  .mul (.cur 20) (.add (.lit (-1)) (.cur 20)),
  .mul (.cur 20) (.sub (.cur 10) (.add (.lit 1) (.cur 8))),
  .mul (.cur 20) (.cur 11),
  .mul (.cur 20) (.cur 12),
  -- SUCC
  .mul (.cur 0) (.mul (.add (.lit (-2)) (.cur 7)) (.cur 23)),
  .mul (.cur 0) (.sub (.mul (.add (.lit (-2)) (.cur 7)) (.cur 24))
    (.add (.lit 1) (.mul (.cur 23) (.lit (-1))))),
  .sub (.mul (.cur 0) (.cur 23)) (.cur 25),
  .mul (.cur 25) (.cur 9),
  .mul (.cur 25) (.sub (.add (.add (.lit (-1)) (.cur 1)) (.mul (.cur 8) (.lit (-1))))
    (.add (.cur 26) (.mul (.cur 27) (.lit 65536)))),
  .mul (.cur 25) (.add (.lit (-1)) (.cur 25)),
  .mul (.cur 25) (.sub (.cur 10) (.cur 31)),
  .mul (.cur 25) (.cur 11),
  .mul (.cur 25) (.sub (.cur 12) (.lit 1)),
  -- MAX
  .mul (.cur 0) (.mul (.add (.lit (-3)) (.cur 7)) (.cur 34)),
  .mul (.cur 0) (.sub (.mul (.add (.lit (-3)) (.cur 7)) (.cur 35))
    (.add (.lit 1) (.mul (.cur 34) (.lit (-1))))),
  .sub (.mul (.cur 0) (.cur 34)) (.cur 36),
  .mul (.cur 36) (.sub (.add (.add (.lit (-1)) (.cur 1)) (.mul (.cur 8) (.lit (-1))))
    (.add (.cur 37) (.mul (.cur 38) (.lit 65536)))),
  .mul (.cur 36) (.add (.lit (-1)) (.cur 36)),
  .mul (.cur 36) (.sub (.add (.add (.lit (-1)) (.cur 1)) (.mul (.cur 9) (.lit (-1))))
    (.add (.cur 39) (.mul (.cur 40) (.lit 65536)))),
  .mul (.cur 36) (.mul (.cur 53) (.add (.lit (-1)) (.cur 53))),
  .sub (.mul (.cur 53) (.add (.cur 44) (.mul (.cur 50) (.lit (-1))))) (.cur 54),
  .mul (.cur 36) (.sub (.add (.add (.mul (.cur 54) (.lit 2)) (.mul (.cur 44) (.lit (-1))))
    (.cur 50)) (.add (.cur 55) (.mul (.cur 56) (.lit 65536)))),
  .mul (.cur 36) (.sub (.cur 10) (.add (.cur 50) (.cur 54))),
  .sub (.mul (.cur 45) (.cur 51)) (.cur 57),
  .sub (.mul (.cur 46) (.cur 52)) (.cur 58),
  .mul (.cur 36) (.sub (.cur 11) (.cur 57)),
  .mul (.cur 36) (.sub (.cur 12) (.add (.add (.cur 46) (.cur 52)) (.mul (.cur 58) (.lit (-1))))),
  -- IMAX
  .mul (.cur 0) (.mul (.add (.lit (-4)) (.cur 7)) (.cur 59)),
  .mul (.cur 0) (.sub (.mul (.add (.lit (-4)) (.cur 7)) (.cur 60))
    (.add (.lit 1) (.mul (.cur 59) (.lit (-1))))),
  .sub (.mul (.cur 0) (.cur 59)) (.cur 61),
  .mul (.cur 61) (.sub (.add (.add (.lit (-1)) (.cur 1)) (.mul (.cur 8) (.lit (-1))))
    (.add (.cur 62) (.mul (.cur 63) (.lit 65536)))),
  .mul (.cur 61) (.add (.lit (-1)) (.cur 61)),
  .mul (.cur 61) (.sub (.add (.add (.lit (-1)) (.cur 1)) (.mul (.cur 9) (.lit (-1))))
    (.add (.cur 64) (.mul (.cur 65) (.lit 65536)))),
  .mul (.cur 61) (.mul (.cur 78) (.add (.lit (-1)) (.cur 78))),
  .sub (.mul (.cur 78) (.add (.cur 69) (.mul (.cur 75) (.lit (-1))))) (.cur 79),
  .mul (.cur 61) (.sub (.add (.add (.mul (.cur 79) (.lit 2)) (.mul (.cur 69) (.lit (-1))))
    (.cur 75)) (.add (.cur 80) (.mul (.cur 81) (.lit 65536)))),
  .mul (.cur 61) (.sub (.cur 10) (.add (.cur 75) (.cur 79))),
  .mul (.cur 61) (.sub (.cur 11) (.cur 76)),
  .mul (.cur 61) (.sub (.cur 12) (.cur 77)),
  -- exactly one kind on a live row, no provider on a padding row
  .sub (.add (.add (.add (.add (.cur 17) (.cur 20)) (.cur 25)) (.cur 36)) (.cur 61)) (.cur 0),
  .mul (.add (.lit 1) (.mul (.cur 0) (.lit (-1)))) (.cur 82)]

def interactions : List Interaction := [
  ⟨0, [.cur 3], .cur 0, 1⟩,
  ⟨124, [.cur 4], .cur 0, 1⟩,
  ⟨0, [.cur 5], .cur 2, 1⟩,
  ⟨124, [.cur 6], .cur 2, 1⟩,
  ⟨0, [.cur 13], .cur 0, 1⟩,
  ⟨124, [.cur 14], .cur 0, 1⟩,
  ⟨0, [.cur 21], .cur 20, 1⟩,
  ⟨124, [.cur 22], .cur 20, 1⟩,
  ⟨0, [.cur 26], .cur 25, 1⟩,
  ⟨124, [.cur 27], .cur 25, 1⟩,
  ⟨4, [.cur 8, .cur 28, .cur 29, .cur 30, .cur 31, .cur 32, .cur 33], .cur 25, 1⟩,
  ⟨0, [.cur 37], .cur 36, 1⟩,
  ⟨124, [.cur 38], .cur 36, 1⟩,
  ⟨0, [.cur 39], .cur 36, 1⟩,
  ⟨124, [.cur 40], .cur 36, 1⟩,
  ⟨4, [.cur 8, .cur 41, .cur 42, .cur 43, .cur 44, .cur 45, .cur 46], .cur 36, 1⟩,
  ⟨4, [.cur 9, .cur 47, .cur 48, .cur 49, .cur 50, .cur 51, .cur 52], .cur 36, 1⟩,
  ⟨0, [.cur 55], .cur 36, 1⟩,
  ⟨124, [.cur 56], .cur 36, 1⟩,
  ⟨0, [.cur 62], .cur 61, 1⟩,
  ⟨124, [.cur 63], .cur 61, 1⟩,
  ⟨0, [.cur 64], .cur 61, 1⟩,
  ⟨124, [.cur 65], .cur 61, 1⟩,
  ⟨4, [.cur 8, .cur 66, .cur 67, .cur 68, .cur 69, .cur 70, .cur 71], .cur 61, 1⟩,
  ⟨4, [.cur 9, .cur 72, .cur 73, .cur 74, .cur 75, .cur 76, .cur 77], .cur 61, 1⟩,
  ⟨0, [.cur 80], .cur 61, 1⟩,
  ⟨124, [.cur 81], .cur 61, 1⟩,
  ⟨4, [.cur 1, .cur 7, .cur 8, .cur 9, .cur 10, .cur 11, .cur 12], .neg (.cur 82), 0⟩]

def air : Air := ⟨8, zeros, interactions⟩

/-- AIR 8 of the key has exactly the constraints and interactions above. -/
def checkAir (key : OracleCircuit) : Bool :=
  match key.circuit.airs[8]? with
  | none => false
  | some actual =>
    decide (actual.id = 8 ∧ actual.zeros = zeros ∧ actual.interactions = interactions)

theorem air_of_check {key : OracleCircuit} (checked : checkAir key = true) :
    key.circuit.airs[8]? = some air := by
  unfold checkAir at checked
  split at checked
  · contradiction
  · next actual airAt =>
    obtain ⟨id, zeros, interactions⟩ := actual
    obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true checked
    exact airAt

/-- The key that the checked decoder returns is the candidate circuit, on
which `Proof/K/Levels/Check.lean` runs `checkAir`. -/
theorem candidate_of_decoded {key : OracleCircuit}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key) :
    Generated.candidateCircuit = some key :=
  (Generated.decodeCircuitChecked_iff.mp (Generated.decodeCheckedKernel_iff.mp decoded).1).1

end VLean.K.Levels
