import Lean

universe u

def G1UnitWitness (x : PUnit.{u}) : PUnit.rec (motive := fun _ => Type) Nat x := (0 : Nat)

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let env ← getEnv
    let .recInfo recInfo := (← getConstInfo ``PUnit.rec) | throwError "expected a recursor"
    if recInfo.k then throwError "unexpected K flag"
    for l in [Level.param `u, Level.zero] do
      let family := mkConst ``PUnit [l]
      withLocalDeclD `x family fun x => do
        let motive := mkLambda `_ .default family (mkSort (.succ .zero))
        let e := mkAppN (mkConst ``PUnit.rec [.succ (.succ .zero), l]) #[motive, mkConst ``Nat, x]
        let lctx ← getLCtx
        let .ok _ := Kernel.check env lctx e | throwError "ill-typed recursor application"
        let .ok result := Kernel.whnf env lctx e | throwError "kernel reduction failed"
        let expected := if l == .zero then e else mkConst ``Nat
        unless result == expected do throwError "at universe {l}, expected {expected}, got {result}"
