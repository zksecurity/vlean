import Proof.K.Bounds
import Proof.Swirl.Row

/-! The two range providers exported from `crates/vlean-circuit/src/base_airs.rs`. -/

set_option autoImplicit false
namespace VLean.K.Range

open Swirl

def rangeProvider (bus : Nat) : Interaction :=
  ⟨bus, [.cur 0], .neg (.cur 1), 0⟩

def rangeAir (id bus bits : Nat) : Air :=
  ⟨id, [
    .mul .first (.cur 0),
    .mul .transition (.sub (.next 0) (.add (.cur 0) (.lit 1))),
    .mul .last (.sub (.cur 0) (.lit (ofNat (2 ^ bits - 1))))],
    [rangeProvider bus]⟩

private def airMatches (expected : Air) (actual : Option Air) : Bool :=
  match actual with
  | none => false
  | some air => decide (air.id = expected.id ∧ air.zeros = expected.zeros ∧
                        air.interactions = expected.interactions)

def providersMatch (key : OracleCircuit) : Bool :=
  airMatches (rangeAir 0 0 16) key.circuit.airs[0]? &&
  airMatches (rangeAir 1 124 12) key.circuit.airs[1]?

private theorem airMatches_sound {expected : Air} {actual : Option Air}
    (h : airMatches expected actual = true) : actual = some expected := by
  cases actual with
  | none => contradiction
  | some air =>
    have eq := of_decide_eq_true h
    obtain ⟨id, zeros, interactions⟩ := air
    obtain ⟨id', zeros', interactions'⟩ := expected
    obtain ⟨rfl, rfl, rfl⟩ := eq
    rfl

theorem providers_of_match {key : OracleCircuit} (h : providersMatch key = true) :
    key.circuit.airs[0]? = some (rangeAir 0 0 16) ∧
    key.circuit.airs[1]? = some (rangeAir 1 124 12) := by
  simp only [providersMatch, Bool.and_eq_true] at h
  exact ⟨airMatches_sound h.1, airMatches_sound h.2⟩

private theorem nextValue {rows : Trace} {pv : Array F} {j : Nat}
    (hj : j + 1 < rows.size) :
    cell (frameAt rows pv j).next 0 = cell (frameAt rows pv (j + 1)).cur 0 := by
  simp [frameAt, Nat.mod_eq_of_lt hj]

/-- Every checked provider row enumerates its own index, without field wrap. -/
theorem provider_row_index {id bus bits : Nat} {params pv : Array F} {rows : Trace}
    {events : Nat → List Event}
    (small : rows.size < 2013265921)
    (checked : ∀ j, j < rows.size →
      row (rangeAir id bus bits) params (frameAt rows pv j) = some (events j))
    (j : Nat) (hj : j < rows.size) :
    (cell (frameAt rows pv j).cur 0).val = j := by
  induction j with
  | zero =>
    have z := (row_total (checked 0 hj)).1 (.mul .first (.cur 0)) (by simp [rangeAir])
    change (1 : F) * cell (frameAt rows pv 0).cur 0 = 0 at z
    rw [Fin.one_mul] at z
    rw [z]
    rfl
  | succ j ih =>
    have hj' : j < rows.size := by omega
    have z := (row_total (checked j hj')).1
      (.mul .transition (.sub (.next 0) (.add (.cur 0) (.lit 1)))) (by simp [rangeAir])
    have notLast : (frameAt rows pv j).last = false := by simp [frameAt, show j + 1 ≠ rows.size by omega]
    simp only [total, notLast, Bool.false_eq_true, ite_false, Fin.one_mul, nextValue hj] at z
    have eq : cell (frameAt rows pv (j + 1)).cur 0 =
        cell (frameAt rows pv j).cur 0 + 1 := by grind
    rw [eq, Fin.val_add, ih hj']
    exact Nat.mod_eq_of_lt (by omega : j + (1 : F).val < 2013265921)

private theorem provider_last {id bus bits : Nat} {params pv : Array F} {rows : Trace}
    {events : Nat → List Event} (nonempty : 0 < rows.size) (small : rows.size < 2013265921)
    (fits : 2 ^ bits ≤ 2013265921)
    (checked : ∀ j, j < rows.size →
      row (rangeAir id bus bits) params (frameAt rows pv j) = some (events j)) :
    rows.size = 2 ^ bits := by
  have hj : rows.size - 1 < rows.size := by omega
  have last : (frameAt rows pv (rows.size - 1)).last = true := by
    simp [frameAt, show rows.size - 1 + 1 = rows.size by omega]
  have z := (row_total (checked (rows.size - 1) hj)).1
    (.mul .last (.sub (.cur 0) (.lit (ofNat (2 ^ bits - 1))))) (by simp [rangeAir])
  simp only [total, last, ite_true, Fin.one_mul] at z
  have eq : cell (frameAt rows pv (rows.size - 1)).cur 0 = ofNat (2 ^ bits - 1) := by grind
  have same := (provider_row_index small checked _ hj).symm.trans (congrArg Fin.val eq)
  have positive : 0 < 2 ^ bits := Nat.two_pow_pos _
  change rows.size - 1 = (2 ^ bits - 1) % 2013265921 at same
  rw [Nat.mod_eq_of_lt (by omega)] at same
  omega

/-- A present provider trace has exactly the specified size. Each emitted
message is a singleton with the corresponding row index. -/
theorem provider_table {id bus bits : Nat} {s : AirShape} {params pv : Array F}
    {height : Option Nat} {trace : Option Trace} {out : List Event}
    (facts : TableFacts (rangeAir id bus bits) s params pv height trace out)
    (small : (trace.getD #[]).size < 2013265921) (fits : 2 ^ bits ≤ 2013265921) :
    (trace.isSome → (trace.getD #[]).size = 2 ^ bits) ∧
    ∀ e ∈ out, ∃ x : F, e.1 = (bus, [x]) ∧ x.val < 2 ^ bits := by
  let rows := trace.getD #[]
  obtain ⟨events, _, checked⟩ := facts.rows
  have size (h : 0 < rows.size) : rows.size = 2 ^ bits :=
    provider_last h small fits checked
  constructor
  · intro present
    apply size
    cases height with
    | none => simp [(facts.absent rfl).1] at present
    | some k =>
      obtain ⟨t, hTrace, hSize, _⟩ := facts.present k rfl
      simpa [rows, hTrace, hSize] using Nat.two_pow_pos k
  · intro e he
    obtain ⟨j, hj, evs, mem, rowOK⟩ := table_event_mem _ _ _ _ _ _ _ facts _ he
    have r := (row_total rowOK).2
    rw [r] at mem
    have eq : e = emit params (frameAt rows pv j) (rangeProvider bus) := by
      simpa [rangeAir] using mem
    refine ⟨cell (frameAt rows pv j).cur 0, by rw [eq]; rfl, ?_⟩
    change j < rows.size at hj
    rw [provider_row_index small checked j hj, ← size (by omega)]
    exact hj

end VLean.K.Range
