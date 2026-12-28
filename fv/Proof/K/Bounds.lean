import Proof.K.Generated
import Proof.K.Bounds.Height
import Proof.K.Bounds.Match

set_option autoImplicit false
namespace VLean.K.Generated

open VLean.Swirl

/-- K's single VK height limit, including its final Poseidon2 coefficient. -/
def heightLimit : HeightLimit := Generated.limits[0]'(by decide)

private theorem decodeCircuit_fields {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    (decoded : decodeCircuit slots = some key) :
    key.circuit.airs.length = providerAir ∧
      key.circuit.shapes = shapes ∧ key.circuit.limits = [heightLimit] := by
  simp only [decodeCircuit, Option.bind_eq_bind, Option.bind_eq_some_iff] at decoded
  obtain ⟨airs, _, _, hlength, hkey⟩ := decoded
  cases hkey
  exact ⟨beq_iff_eq.mp (guard_some hlength), rfl, rfl⟩

/-- Decode K normally, then check the VK order and slot budgets of the
decoded AIRs. The check inspects only AIR IDs and interaction-list lengths. -/
def decodeCircuitChecked (slots : Nat → Array SetupSlot) : Option OracleCircuit := do
  let key ← decodeCircuit slots
  guard (heightLimit.covers key.circuit.airs)
  return key

theorem decodeCircuitChecked_iff {slots : Nat → Array SetupSlot} {key : OracleCircuit} :
    decodeCircuitChecked slots = some key ↔
      decodeCircuit slots = some key ∧ heightLimit.covers key.circuit.airs = true := by
  simp [decodeCircuitChecked, Option.bind_eq_bind, Option.bind_eq_some_iff, guard]

set_option maxRecDepth 8192 in
private theorem shapes_length : shapes.length = providerAir + 1 := rfl

set_option maxRecDepth 8192 in
private theorem coefficients_length : heightLimit.coefficients.length = providerAir + 1 :=
  rfl

/-- Every modeled event fits the height budget even after charging the omitted
provider's padded height at its VK coefficient of two. -/
theorem event_bound_of_layout {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event}
    (decoded : decodeCircuit slots = some key)
    (cover : heightLimit.covers key.circuit.airs = true)
    (ev : evaluate key.circuit params pvs heights traces = some events) :
    events.length + 2 * paddedHeight key.circuit.skipLog (heights[providerAir]?).join <
      2013265921 := by
  obtain ⟨hair, hshapes, hlimits⟩ := decodeCircuit_fields decoded
  have bound := evaluate_length_add_unmodeled_charges_lt
    (by rw [hlimits]; exact List.mem_cons_self) cover ev
  change _ < 2013265921 at bound
  rw [hair] at bound
  have shape := (evaluate_guard ev).1
  simp only [checkShape, Bool.and_eq_true, beq_iff_eq] at shape
  have hlen : heights.length = providerAir + 1 := by
    rw [← shape.1.1.1.1.2, hshapes]
    exact shapes_length
  have hi : providerAir < heights.length := by omega
  have hlog := List.getElem?_eq_getElem hi
  have hcharge : (heightLimit.charges key.circuit.skipLog heights)[providerAir]? =
      some (2 * paddedHeight key.circuit.skipLog heights[providerAir]) := by
    have coeff : heightLimit.coefficients[providerAir]? = some 2 := by decide
    simp [HeightLimit.charges, List.getElem?_zipWith, coeff, hlog]
  have htail : (heightLimit.charges key.circuit.skipLog heights).drop providerAir =
      [2 * paddedHeight key.circuit.skipLog heights[providerAir]] := by
    have hlen' : (heightLimit.charges key.circuit.skipLog heights).length =
        providerAir + 1 := by
      simp [HeightLimit.charges, hlen, coefficients_length]
    obtain ⟨n, hn⟩ := List.length_eq_one_iff.mp
      (show ((heightLimit.charges key.circuit.skipLog heights).drop providerAir).length = 1 by
        simp [hlen'])
    have hfirst := congrArg (fun (l : List Nat) => l[0]?) hn
    simp [List.getElem?_drop, hcharge] at hfirst
    rw [hn, ← hfirst]
  simpa [htail, hlog] using bound

/-- Accepted K evaluations contain fewer events than the field characteristic.
Slot replacement inventories are arbitrary provided checked decoding succeeds. -/
theorem event_bound {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event}
    (decoded : decodeCircuitChecked slots = some key)
    (ev : evaluate key.circuit params pvs heights traces = some events) :
    events.length < 2013265921 := by
  obtain ⟨hdecode, hcover⟩ := decodeCircuitChecked_iff.mp decoded
  have := event_bound_of_layout hdecode hcover ev
  omega

end VLean.K.Generated
