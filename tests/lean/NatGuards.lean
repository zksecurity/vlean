import Lean
open Lean Elab Command

/-! Declarations for the evaluation-guard tests (`docs/rules.md` section 7.4).

The first group is accepted by the kernel. Their certificates unfold `Nat` primitives where the
kernel's `reduce_nat` returns no result, or evaluate them within the guards.

`Nat.addX`, `Nat.mulX` and `Nat.powX` copy `Nat.add`, `Nat.mul` and `Nat.pow` with their
auxiliary definitions. A test renames `addX`, `mulX` and `powX` in the export, which gives each
copy the address of the original. The kernel accepts the guard declarations below only because
it does not accelerate the copies; with the originals it refuses each of them. The copies of
`Nat.add` and `Nat.pow` carry `abbrev` and `opaque` hints, which are not hashed, so that the
kernel unfolds the addition first. -/

axiom guardAxiom : Nat

theorem addOne (n : Nat) : Nat.add n 1 = Nat.succ n := rfl
theorem powSucc (n : Nat) : Nat.pow 2 (Nat.succ n) = Nat.mul (Nat.pow 2 n) 2 := rfl
theorem axiomAdd : Nat.add guardAxiom 1 = Nat.succ guardAxiom := rfl
theorem recAdd (n : Nat) :
    Nat.add (Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih) n) 1 =
      Nat.succ (Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih) n) := rfl
theorem projAdd (p : Nat × Nat) : Nat.add p.1 1 = Nat.succ p.1 := rfl
theorem lengthCons (a : Nat) (l : List Nat) : (a :: l).length = l.length + 1 := rfl
theorem iotaSucc : Nat.rec (motive := fun _ => Nat) 0 (fun _ _ => 1) (Nat.succ guardAxiom) = 1 :=
  rfl
theorem iotaSuccPoly.{u} (α : Sort u) (x y : α) :
    Nat.rec (motive := fun _ => α) x (fun _ _ => y) (Nat.succ guardAxiom) = y := rfl
theorem smallGuard : Nat.add (Nat.pow 2 50) 0 = Nat.pow 2 50 := rfl

-- The kernel never evaluates these powers.
def bigPower : Nat := Nat.pow (nat_lit 2) (nat_lit 5000000000)
theorem bigPowerRefl :
    Nat.pow (nat_lit 2) (nat_lit 5000000000) = Nat.pow (nat_lit 2) (nat_lit 5000000000) := rfl

def copyHints : Name → ReducibilityHints → ReducibilityHints
  | `Nat.addX, _ => .abbrev
  | `Nat.powX, _ => .opaque
  | _, hints => hints

run_cmd liftCoreM do
  let pairs : List (Name × Name) := [``Nat.add, ``Nat.mul, ``Nat.pow].flatMap fun n =>
    let x := Name.mkStr n.getPrefix (n.getString! ++ "X")
    [(n ++ `match_1, x ++ `match_1), (n ++ `_f, x ++ `_f), (n, x)]
  let rename (e : Expr) : Expr := e.replace fun
    | .const n us => (pairs.lookup n).map (Expr.const · us)
    | _ => none
  for (src, dst) in pairs do
    let .defnInfo d ← getConstInfo src | throwError "{src} is not a definition"
    addDecl <| .defnDecl
      { d with name := dst, type := rename d.type, value := rename d.value, all := [dst],
               hints := copyHints dst d.hints }

run_cmd liftCoreM do
  let lit (n : Nat) : Expr := .lit (.natVal n)
  let nat := mkConst ``Nat
  let one := Level.succ .zero
  let eq (a b : Expr) := mkApp3 (mkConst ``Eq [one]) nat a b
  let refl (a : Expr) := mkApp2 (mkConst ``Eq.refl [one]) nat a
  let big := mkApp2 (mkConst `Nat.powX) (lit 2) (lit 5000000000)
  let sum := mkApp2 (mkConst `Nat.addX) big (lit 0)
  addDecl <| .thmDecl { name := `natGuard, levelParams := [], type := eq sum big, value := refl sum }
  addDecl <| .defnDecl
    { name := `natGuardValue, levelParams := [], type := eq sum big, value := refl sum,
      hints := .regular 1, safety := .safe }
  let arrow := Expr.forallE `m nat (.forallE `n nat nat .default) .default
  addDecl <| .defnDecl
    { name := `myPow, levelParams := [], type := arrow, value := mkConst `Nat.powX,
      hints := .regular 4, safety := .safe }
  -- The largest exponent and any shift of zero pass the 32-bit count guard.
  let pow1 := mkApp2 (mkConst ``Nat.pow) (lit 1) (lit 4294967295)
  addDecl <| .thmDecl
    { name := `powBaseMax, levelParams := [], type := eq pow1 (lit 1), value := refl pow1 }
  let shift0 := mkApp2 (mkConst ``Nat.shiftLeft) (lit 0) (lit 5000000000)
  addDecl <| .thmDecl
    { name := `shiftZeroHuge, levelParams := [], type := eq shift0 (lit 0), value := refl shift0 }
  let other := mkApp2 (mkConst `myPow) (lit 2) (lit 5000000000)
  addDecl <| .thmDecl
    { name := `myPowGuard, levelParams := [], type := eq big other, value := refl big }
