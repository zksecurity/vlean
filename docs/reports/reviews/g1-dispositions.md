# G1 findings and status

## Blocking specification finding

Section 8.14.1 of DESIGN.md gives the one-parameter counterexample.
The owner needs to settle how an authenticated judgment justifies the
data branch of a projection across universe assignments. Strengthening
the validity predicate changes the implication claimed in section 5.1.
Changing the data-branch rule requires its own argument and measurements.
The run stopped before making either change.

For the concrete kernel check we used the v4.36.0 toolchain with asynchronous
elaboration disabled. We passed a definition of type `Nonempty Prop → Prop`
to `Lean.addDecl`. Its body was a lambda returning the raw field-zero
projection from its argument. The kernel reported `(kernel) invalid projection`
on `x.1`. At the same pinned version, `Nonempty.{1} Prop` elaborated and
`Nonempty.{1} Type` failed the argument-universe check.

The committed implementation is partial. At 0cc5606 the joint native test
command passed 65 tests with zero failures. The independent Python vector
checker reported `86 cases, 164 fields, 0 mismatching cases`. The new
replay round trips and mutation tests had not been written. No G1 corpus
comparison, release workspace regression, or key-pin result was obtained.
The circuit intake refuses extended boundary certificates.
