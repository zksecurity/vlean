import Proof.K.Levels.Read
import Proof.Swirl.SatCheck

/-! A satisfiability witness for the level store. The trace below holds seven
live rows, with every kind, and one padding row:

| seq | record | level |
|---|---|---|
| 1 | ZERO | `zero` |
| 2 | PARAM 6 | `param 6` |
| 3 | SUCC 1 | `succ zero` |
| 4 | MAX 3 2 | `max (succ zero) (param 6)` |
| 5 | IMAX 2 4 | `imax (param 6) (max (succ zero) (param 6))` |
| 7 | MAX 1 1 | `max zero zero` |
| 8 | IMAX 4 7 | `imax (max (succ zero) (param 6)) (max zero zero)` |

Every row satisfies all 62 constraints of AIR 8, and the nine child lookups
cancel against the provider counts of the rows they name. So no kind is
excluded by the constraints, and the hypotheses of `interprets_of_nodes` hold
on a store with every kind. The range lookups of the trace are answered by
the range tables, which are not part of this witness. -/

set_option autoImplicit false
namespace VLean.K.Levels.Witness
open Swirl Stores

def store : Trace := #[
  #[1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2013265920, 0, 0, 0, 0, 1006632960,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 671088640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 503316480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 3],
  #[1, 2, 1, 2, 0, 0, 0, 1, 6, 0, 7, 0, 0, 7, 0, 0, 1, 0, 1, 0, 1, 6, 0, 0, 2013265920, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1006632960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 671088640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  #[1, 3, 1, 3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 1006632961, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0,
    0, 0, 0, 0, 1, 0, 0, 2013265920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1006632960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[1, 4, 1, 4, 0, 0, 0, 3, 3, 2, 7, 0, 1, 7, 0, 0, 1342177281, 0, 0, 1006632961, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 6, 0, 7, 0, 0, 0, 0, 7,
    0, 0, 0, 0, 2013265920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  #[1, 5, 1, 5, 0, 1, 0, 4, 2, 4, 7, 0, 1, 7, 0, 0, 1509949441, 0, 0, 1342177281, 0, 0, 0, 0,
    1006632961, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 1, 6, 0, 7, 0, 0, 3, 3, 2, 7, 0, 1, 1, 0, 0, 0, 0],
  #[1, 7, 1, 7, 0, 0, 0, 3, 1, 1, 0, 1, 0, 0, 0, 0, 1342177281, 0, 0, 1006632961, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 5, 0, 5, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0,
    0, 1, 0, 0, 2013265920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[1, 8, 0, 8, 0, 0, 0, 4, 4, 7, 7, 1, 0, 7, 0, 0, 1509949441, 0, 0, 1342177281, 0, 0, 0, 0,
    1006632961, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 3, 3, 2, 7, 0, 1, 3, 1, 1, 0, 1, 0, 1, 7, 7, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Each row is accepted by AIR 8, on its frame in the trace. -/
theorem accepted : ∀ j, j < store.size → (row air #[] (frameAt store #[] j)).isSome = true := by
  decide +kernel

/-- The live rows carry the five kinds. -/
theorem kinds : (List.range 8).map (fun j => (cell (frameAt store #[] j).cur 0,
    cell (frameAt store #[] j).cur 7)) =
    [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 3), (1, 4), (0, 0)] := by
  decide +kernel

/-- The events of all rows on the level bus. -/
def levelEvents : List Event :=
  ((List.range store.size).flatMap fun j => (row air #[] (frameAt store #[] j)).getD []).filter
    fun e => e.1.1 == 4

/-- The rows send nine unit lookups of child records. -/
theorem lookups : (levelEvents.filter fun e => e.2 == 1).length = 9 := by
  decide +kernel

/-- The child lookups are answered by the rows of the trace itself. -/
theorem level_bus_balanced : Balanced levelEvents :=
  balancedCheck_sound (by decide +kernel)

/-- A batch whose only trace is the level store. -/
def traces : List (Option Trace) := List.replicate 8 none ++ [some store]

/-- The live row at an index. -/
def rows (id : F) : Option (Array F) :=
  store.find? fun row => cell row 0 == 1 && cell row 1 == id

private theorem zeroRecord : decode rows 1 = .zero :=
  decode_zero (row := store[0]) (by decide +kernel) (by decide +kernel)

private theorem paramRecord : decode rows 2 = .param 6 :=
  decode_param (row := store[1]) (by decide +kernel) (by decide +kernel)

private theorem succRecord : decode rows 3 = .succ .zero :=
  (decode_succ (row := store[2]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans (congrArg Level.succ zeroRecord)

private theorem maxRecord : decode rows 4 = .max (.succ .zero) (.param 6) :=
  (decode_max (row := store[3]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans (congrArg₂ Level.max succRecord paramRecord)

private theorem bottomRecord : decode rows 7 = .max .zero .zero :=
  (decode_max (row := store[5]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans (congrArg₂ Level.max zeroRecord zeroRecord)

/-- The decoder reads the last record as written in the table above. -/
theorem decoded :
    decode rows 8 = .imax (.max (.succ .zero) (.param 6)) (.max .zero .zero) :=
  (decode_imax (row := store[6]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans (congrArg₂ Level.imax maxRecord bottomRecord)

/-- The stored lpb, zero flag and positive flag of the last record are the
attributes of the level it decodes to. -/
theorem flags :
    (cell store[6] 10).val = Core.lpb (decode rows 8) ∧
    cell store[6] 11 = (if (decode rows 8).isZero then 1 else 0) ∧
    cell store[6] 12 = (if Core.positive (decode rows 8) then 1 else 0) := by
  rw [decoded]
  decide +kernel

private theorem readAt (j : Nat) (inBounds : j < store.size)
    (live : cell (frameAt store #[] j).cur 0 = 1) :
    ReadAt traces .level store j (cell (frameAt store #[] j).cur 1)
      (Store.fields .level (frameAt store #[] j).cur) :=
  ⟨rfl, inBounds, live, rfl, rfl⟩

private theorem flagged (j : Nat) {id lpb zero positive : F} (inBounds : j < store.size)
    (live : cell (frameAt store #[] j).cur 0 = 1)
    (index : cell (frameAt store #[] j).cur 1 = id)
    (lpbEq : cell (frameAt store #[] j).cur 10 = lpb)
    (zeroEq : cell (frameAt store #[] j).cur 11 = zero)
    (positiveEq : cell (frameAt store #[] j).cur 12 = positive) :
    Flagged traces id lpb zero positive :=
  ⟨store, j, _, index ▸ readAt j inBounds live, lpbEq, zeroEq, positiveEq⟩

private theorem row_of_read {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (found : ReadAt traces .level trace j id fields) :
    trace = store ∧ j < store.size ∧ cell (frameAt store #[] j).cur 0 = 1 ∧
      id = cell (frameAt store #[] j).cur 1 := by
  have same : store = trace :=
    Option.some.inj (Option.some.inj
      ((show traces[Store.air .level]? = some (some store) from rfl).symm.trans found.traceAt))
  subst same
  exact ⟨rfl, found.inBounds, found.live, found.indexEq⟩

private theorem located : ∀ j, j < store.size → cell (frameAt store #[] j).cur 0 = 1 →
    rows (cell (frameAt store #[] j).cur 1) = some (frameAt store #[] j).cur := by
  decide +kernel

/-- Each live row has the shape of `Node`, with its children among the rows. -/
private theorem node : ∀ j, j < store.size → cell (frameAt store #[] j).cur 0 = 1 →
    Node traces (frameAt store #[] j).cur
  | 0, _, _ => .zero (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 1, _, _ => .param (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 2, _, _ => .succ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (flagged 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl rfl)
      (by decide +kernel) (by decide +kernel)
  | 3, _, _ => .max (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (flagged 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl)
      (flagged 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 4, _, _ => .imax (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (flagged 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl)
      (flagged 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 5, _, _ => .max (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (flagged 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl)
      (flagged 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 6, _, _ => .imax (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (flagged 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl)
      (flagged 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 7, _, live => absurd live (by decide +kernel)
  | _ + 8, inBounds, _ => absurd inBounds (by rw [show store.size = 8 from rfl]; omega)

/-- The decoder reads the whole trace: each live row denotes its level. -/
theorem interprets : Interprets traces (decode rows) :=
  interprets_of_nodes
    (fun _ _ _ _ found => by
      obtain ⟨rfl, inBounds, live, rfl⟩ := row_of_read found
      exact located _ inBounds live)
    (fun _ _ _ _ found => by
      obtain ⟨rfl, inBounds, live, _⟩ := row_of_read found
      exact node _ inBounds live)

/-- The last record, an IMAX with its zero flag set, is live at index 8. -/
theorem last_read : ReadAt traces .level store 6 8 [4, 4, 7, 7, 1, 0] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The reading of the last record is zero for every universe assignment. -/
theorem last_isZero : (decode rows 8).isZero = true :=
  (interprets store 6 8 _ last_read).isZero_of_flag (by decide +kernel)

end VLean.K.Levels.Witness

#print axioms VLean.K.Levels.Witness.accepted
#print axioms VLean.K.Levels.Witness.kinds
#print axioms VLean.K.Levels.Witness.lookups
#print axioms VLean.K.Levels.Witness.level_bus_balanced
#print axioms VLean.K.Levels.Witness.decoded
#print axioms VLean.K.Levels.Witness.flags
#print axioms VLean.K.Levels.Witness.interprets
#print axioms VLean.K.Levels.Witness.last_read
#print axioms VLean.K.Levels.Witness.last_isZero
