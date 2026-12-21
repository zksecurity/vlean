/-
Every nontrivial zero of the Riemann zeta function has real part 1/2.
Mathlib defines RiemannHypothesis in NumberTheory.LSeries.RiemannZeta.
The manifest pins that definition. VLean compares the claim with this statement.
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option autoImplicit false

public theorem riemannHypothesis : RiemannHypothesis := by
  sorry
