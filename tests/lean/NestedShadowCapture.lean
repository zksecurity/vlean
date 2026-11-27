set_option genSizeOf false
set_option genInjectivity false

-- An ordinary mutual family. The forged certificate of the tests reuses it as the private
-- (shadow) block of `CapT`, so that the container `CapJ` below names a member of that block.
mutual
  inductive CapS : Type where
    | base : CapS
    | nest : CapA → CapS
  inductive CapA : Type where
    | mk : CapS → CapA
end

-- A container whose constructor takes the ordinary type `CapS` and ignores its parameter.
inductive CapJ (α : Type) : Type where
  | mk : CapS → CapJ α

-- The nested block under test. The kernel's auxiliary block is
-- `CapT.nest : Aux → CapT`, `Aux.mk : CapS → Aux`, with `CapS` an external type.
inductive CapT : Type where
  | base : CapT
  | nest : CapJ CapT → CapT

-- A well-formed analogue whose honest restoration rows have the shape the forged certificate
-- needs: here the container field really is the nested type.
inductive CapJ2 (α : Type) : Type where
  | mk : α → CapJ2 α

inductive CapT2 : Type where
  | base : CapT2
  | nest : CapJ2 CapT2 → CapT2

-- A well-typed definition over the kernel's recursor of `CapT`. With the kernel's rule
-- `CapT.rec_1 .. (CapJ.mk x) ==> mk x` it evaluates to `false`.
noncomputable def capD : Bool :=
  @CapT.rec (fun _ => Bool) (fun _ => (Bool → Bool) → Bool → Bool)
    false
    (fun _ ih => ih (fun _ => true) false)
    (fun _ _ z => z)
    (CapT.nest (CapJ.mk CapS.base))

theorem capGood : capD = false := Eq.refl capD

-- The kernel rejects `Eq.refl capD` as a proof of the statement below. The axiom only lets the
-- export record that statement: a theorem's address does not depend on its proof.
axiom capBadHypothesis : capD = true

theorem capBad : capD = true := capBadHypothesis
