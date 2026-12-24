import Proof.K.Range.Inventory

/-! The Slot bus (7) of the exported K circuit and the slot store, AIR 11,
its only provider. Registers and polynomials follow `slot_air`, `expression`
and `declaration_expr` in `crates/vlean-circuit/src/store.rs`, and
`Spec::provide`, `Spec::record` and `Spec::le` in
`crates/vlean-circuit/src/air.rs`. -/

set_option autoImplicit false
namespace VLean.K.Slot

open Swirl

/-- Register 43 of AIR 11. The message is the identifier in column 1 and the
23 payload columns 7–29: kind, universe count, type, value, value flag,
axiom set, rank, name and address. -/
def provider : Interaction :=
  ⟨7, .cur 1 :: (List.range' 7 23).map .cur, .neg (.cur 257), 0⟩

/-- `Spec::provide` forces the multiplicity to zero outside valid rows. -/
def inactive : Expr :=
  .mul (.add (.lit 1) (.mul (.cur 0) (.lit (-1)))) (.cur 257)

/-- The Expr record of an identifier column with its eight payload columns. -/
def exprRecord (id payload gate : Nat) : Interaction :=
  ⟨3, .cur id :: (List.range' payload 8).map .cur, .cur gate, 1⟩

/-- `expression(s, v, slot.ty)` and `expression(s, has, slot.value)`. -/
def records : List (Nat × Interaction) :=
  [(19, exprRecord 9 45 0), (22, exprRecord 10 56 55)]

/-- The value gate is the product of the valid and value flags. Both
`declaration_expr` calls put zero in the loose-bound and free-variable
bounds, columns 4 and 5 of each record payload. -/
def zeros : List Expr :=
  [.sub (.mul (.cur 0) (.cur 11)) (.cur 55),
    .mul (.cur 0) (.cur 49), .mul (.cur 0) (.cur 50),
    .mul (.cur 55) (.cur 60), .mul (.cur 55) (.cur 61)]

/-- `universes - lpb`, the range-checked operand of `Spec::le`. -/
def slack (lpb : Nat) : Expr :=
  .add (.cur 8) (.mul (.cur lpb) (.lit (-1)))

def checkStore (a : Air) : Bool :=
  records.all (fun (i, request) => decide (a.interactions[i]? = some request)) &&
  zeros.all a.zeros.contains &&
  Range.splitMatches a (.cur 0) (slack 51) (.cur 53) (.cur 54) &&
  Range.splitMatches a (.cur 55) (slack 62) (.cur 64) (.cur 65)

private def checkInteraction (a : Air) (index : Nat) (it : Interaction) : Bool :=
  if it.weight == 1 then Range.requestCountBit a.zeros it.count
  else a.id == 11 && index == 43 && decide (it = provider) && a.zeros.contains inactive

private def storePresent (key : OracleCircuit) : Bool :=
  match key.circuit.airs[11]? with
  | none => false
  | some a => a.id == 11 && decide (a.interactions[43]? = some provider)

/-- Check each interaction on the Slot bus. A weight-one request must have a
bit count. Any other interaction must be register 43 of AIR 11 with its exact
signed count, message and inactive-row constraint. AIR 11 must be present
with its two Expr records, their zero attributes and both universe splits. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a =>
    (a.interactions.zipIdx.all fun (it, index) =>
      it.bus != 7 || checkInteraction a index it) &&
    (a.id != 11 || checkStore a)) &&
  storePresent key

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

/- Controls on the same fixture. The check fails once AIR 11 loses its
inactive-row constraint, a zero attribute, the high limb of a universe split
or its place in the key, and once a request count on AIR 203 is not a bit. -/
#guard Generated.candidateCircuit.any fun key =>
  let edit (id : Nat) (f : Air → Air) : OracleCircuit :=
    { key with circuit := { key.circuit with
        airs := key.circuit.airs.map fun a => if a.id == id then f a else a } }
  !checkInventory (edit 11 fun a => { a with zeros := a.zeros.erase inactive }) &&
  !checkInventory (edit 11 fun a => { a with zeros := a.zeros.erase (.mul (.cur 0) (.cur 49)) }) &&
  !checkInventory (edit 11 fun a =>
    { a with interactions := a.interactions.modify 21 fun it => { it with bus := 0 } }) &&
  !checkInventory (edit 11 fun a => { a with id := 12 }) &&
  !checkInventory (edit 203 fun a =>
    { a with interactions := a.interactions.modify 3 fun it => { it with count := .cur 30 } })

theorem inventory_at {key : OracleCircuit} {a : Air} {i : Nat} {it : Interaction}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (atRegister : a.interactions[i]? = some it) (bus : it.bus = 7) :
    (it.weight = 1 ∧ Range.requestCountBit a.zeros it.count = true) ∨
    (a.id = 11 ∧ i = 43 ∧ it = provider ∧ inactive ∈ a.zeros) := by
  have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem
  have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).1 (it, i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr atRegister)
  simp only [bus, bne_self_eq_false, Bool.false_or, checkInteraction] at hi
  by_cases request : it.weight = 1
  · exact .inl ⟨request, by simpa [request] using hi⟩
  · simp only [beq_eq_false_iff_ne.mpr request, Bool.false_eq_true, ite_false,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hi
    exact .inr ⟨hi.1.1.1, hi.1.1.2, hi.1.2, hi.2⟩

theorem store_at {key : OracleCircuit} {a : Air}
    (checked : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (airId : a.id = 11) : checkStore a = true := by
  have ha := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a airMem
  simpa [airId] using (Bool.and_eq_true_iff.mp ha).2

theorem record_at {a : Air} {i : Nat} {request : Interaction}
    (store : checkStore a = true) (required : (i, request) ∈ records) :
    a.interactions[i]? = some request := by
  simp only [checkStore, Bool.and_eq_true] at store
  exact of_decide_eq_true (List.all_eq_true.mp store.1.1.1 _ required)

theorem zero_mem {a : Air} {e : Expr}
    (store : checkStore a = true) (required : e ∈ zeros) : e ∈ a.zeros := by
  simp only [checkStore, Bool.and_eq_true] at store
  exact List.contains_iff_mem.mp (List.all_eq_true.mp store.1.1.2 _ required)

theorem splits {a : Air} (store : checkStore a = true) :
    Range.splitMatches a (.cur 0) (slack 51) (.cur 53) (.cur 54) = true ∧
    Range.splitMatches a (.cur 55) (slack 62) (.cur 64) (.cur 65) = true := by
  simp only [checkStore, Bool.and_eq_true] at store
  exact ⟨store.1.2, store.2⟩

end VLean.K.Slot
